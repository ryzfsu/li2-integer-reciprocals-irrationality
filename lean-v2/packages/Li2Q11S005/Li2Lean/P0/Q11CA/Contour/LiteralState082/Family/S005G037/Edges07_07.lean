/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G037.Coordinates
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

def q11EdgeS005G037082P07U : Rat := ((-131473182837208111997 : Rat) / 103883198488243500625)
def q11EdgeS005G037082P07LogArgument : Rat := ((17497199916529429342156618303143795328009 : Rat) / 10791718928147796733661713402554375390625)
def q11EdgeS005G037082P07AtanArgument : Rat := ((-131473182837208111997 : Rat) / 14560292276718750000)
theorem q11EdgeS005G037082P07U_exact : q11EdgeS005G037082X - pinnedEdge 7 = q11EdgeS005G037082P07U := by
  have hBridge1 : q11EdgeS005G037082X = N3.frac (-116836676303473390351) (831065587905948005000) := by simp only [q11EdgeS005G037082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (831065587905948005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (103883198488243500625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((-116836676303473390351 : Int) * 32 - (36 : Int) * 831065587905948005000) * (103883198488243500625 : Int) = (-131473182837208111997 : Int) * 831065587905948005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082X - pinnedEdge 7) = N3.frac (-131473182837208111997) (103883198488243500625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G037082P07U = N3.frac (-131473182837208111997) (103883198488243500625) := by simp only [q11EdgeS005G037082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (103883198488243500625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (103883198488243500625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-131473182837208111997 : Int) * 103883198488243500625 = (-131473182837208111997 : Int) * 103883198488243500625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G037082X - pinnedEdge 7) = q11EdgeS005G037082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G037082P07LogArgument_exact : q11EdgeS005G037082P07U ^ 2 + q11EdgeS005G037082Y ^ 2 = q11EdgeS005G037082P07LogArgument := by
  have hBridge1 : q11EdgeS005G037082P07U = N3.frac (-131473182837208111997) (103883198488243500625) := by simp only [q11EdgeS005G037082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (103883198488243500625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (103883198488243500625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (10791718928147796733661713402554375390625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-131473182837208111997 : Int) * (-131473182837208111997 : Int) * (10791718928147796733661713402554375390625 : Int) = (17285197805345953661833351701581295328009 : Int) * 103883198488243500625 * 103883198488243500625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P07U * q11EdgeS005G037082P07U) = N3.frac (17285197805345953661833351701581295328009) (10791718928147796733661713402554375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07U ^ 2) = (q11EdgeS005G037082P07U * q11EdgeS005G037082P07U) := pow_two q11EdgeS005G037082P07U
  have hBridge8 : (q11EdgeS005G037082P07U ^ 2) = N3.frac (17285197805345953661833351701581295328009) (10791718928147796733661713402554375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (23296467642750000 : Int) * (23296467642750000 : Int) * (27626800456058359638173986310539201 : Int) = (542725404629697741627562500000000 : Int) * 166213117581189601 * 166213117581189601 := by decide +kernel
  have hBridge14 : (q11EdgeS005G037082Y * q11EdgeS005G037082Y) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G037082Y ^ 2) = (q11EdgeS005G037082Y * q11EdgeS005G037082Y) := pow_two q11EdgeS005G037082Y
  have hBridge16 : (q11EdgeS005G037082Y ^ 2) = N3.frac (542725404629697741627562500000000) (27626800456058359638173986310539201) := hBridge15.trans hBridge14
  have hInt17 : (10791718928147796733661713402554375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (27626800456058359638173986310539201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (10791718928147796733661713402554375390625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((17285197805345953661833351701581295328009 : Int) * 27626800456058359638173986310539201 + (542725404629697741627562500000000 : Int) * 10791718928147796733661713402554375390625) * (10791718928147796733661713402554375390625 : Int) = (17497199916529429342156618303143795328009 : Int) * 10791718928147796733661713402554375390625 * 27626800456058359638173986310539201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G037082P07U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = N3.frac (17497199916529429342156618303143795328009) (10791718928147796733661713402554375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G037082P07LogArgument = N3.frac (17497199916529429342156618303143795328009) (10791718928147796733661713402554375390625) := by simp only [q11EdgeS005G037082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (10791718928147796733661713402554375390625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (10791718928147796733661713402554375390625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (17497199916529429342156618303143795328009 : Int) * 10791718928147796733661713402554375390625 = (17497199916529429342156618303143795328009 : Int) * 10791718928147796733661713402554375390625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G037082P07U ^ 2) + (q11EdgeS005G037082Y ^ 2)) = q11EdgeS005G037082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G037082P07AtanArgument_exact : q11EdgeS005G037082P07U / q11EdgeS005G037082Y = q11EdgeS005G037082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G037082P07U = N3.frac (-131473182837208111997) (103883198488243500625) := by simp only [q11EdgeS005G037082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (103883198488243500625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14560292276718750000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23296467642750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-131473182837208111997 : Int) * 166213117581189601 * (14560292276718750000 : Int) = (-131473182837208111997 : Int) * 103883198488243500625 * (23296467642750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P07U / q11EdgeS005G037082Y) = N3.frac (-131473182837208111997) (14560292276718750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G037082P07AtanArgument = N3.frac (-131473182837208111997) (14560292276718750000) := by simp only [q11EdgeS005G037082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (14560292276718750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14560292276718750000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-131473182837208111997 : Int) * 14560292276718750000 = (-131473182837208111997 : Int) * 14560292276718750000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P07U / q11EdgeS005G037082Y) = q11EdgeS005G037082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G037082P07LogK : Int := 1
def q11EdgeS005G037082P07LogDown : Rat := ((445674477111 : Rat) / 549755813888)
def q11EdgeS005G037082P07LogUp : Rat := ((891348954223 : Rat) / 1099511627776)
def q11EdgeS005G037082P07LogY : Rat := ((-104081336777 : Rat) / 995430290999)
theorem q11EdgeS005G037082P07LogK_exact : logRed q11EdgeS005G037082P07LogArgument = q11EdgeS005G037082P07LogK := by
  have hBridge1 : q11EdgeS005G037082P07LogArgument = N3.frac (17497199916529429342156618303143795328009) (10791718928147796733661713402554375390625) := by simp only [q11EdgeS005G037082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (10791718928147796733661713402554375390625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-670714830083832914592566650070422711611 : Int) * 17497199916529429342156618303143795328009 + (1087466375569522030749923419537233560212 : Int) * 10791718928147796733661713402554375390625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G037082P07LogArgument.num = (17497199916529429342156618303143795328009 : Int) ∧ q11EdgeS005G037082P07LogArgument.den = (10791718928147796733661713402554375390625 : Nat) := N3.canonical hInt2 (-670714830083832914592566650070422711611) (1087466375569522030749923419537233560212) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 17497199916529429342156618303143795328009 := by decide +kernel
  have hInt6 : (17497199916529429342156618303143795328009 : Nat) < 2 ^ (133 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 17497199916529429342156618303143795328009 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10791718928147796733661713402554375390625 := by decide +kernel
  have hInt9 : (10791718928147796733661713402554375390625 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 10791718928147796733661713402554375390625 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (10791718928147796733661713402554375390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (21583437856295593467323426805108750781250 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (17497199916529429342156618303143795328009 : Int) * 1 * (21583437856295593467323426805108750781250 : Int) = (17497199916529429342156618303143795328009 : Int) * 10791718928147796733661713402554375390625 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P07LogArgument / pow2z (1 : Int)) = N3.frac (17497199916529429342156618303143795328009) (21583437856295593467323426805108750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (21583437856295593467323426805108750781250 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (17497199916529429342156618303143795328009 : Int) * 3 ≤ (4 : Int) * 21583437856295593467323426805108750781250 := by decide +kernel
  have hBridge42 : (q11EdgeS005G037082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (21583437856295593467323426805108750781250 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 21583437856295593467323426805108750781250 ≤ (17497199916529429342156618303143795328009 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G037082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G037082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G037082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 17497199916529429342156618303143795328009 : Int) - (Nat.log2 10791718928147796733661713402554375390625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G037082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G037082P07LogDown_exact : rdn (q11EdgeS005G037082P07LogArgument / pow2z q11EdgeS005G037082P07LogK) = q11EdgeS005G037082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogArgument = N3.frac (17497199916529429342156618303143795328009) (10791718928147796733661713402554375390625) := by simp only [q11EdgeS005G037082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10791718928147796733661713402554375390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21583437856295593467323426805108750781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17497199916529429342156618303143795328009 : Int) * 1 * (21583437856295593467323426805108750781250 : Int) = (17497199916529429342156618303143795328009 : Int) * 10791718928147796733661713402554375390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P07LogArgument / pow2z q11EdgeS005G037082P07LogK) = N3.frac (17497199916529429342156618303143795328009) (21583437856295593467323426805108750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21583437856295593467323426805108750781250 : Nat) := by decide +kernel
  have hInt17 : (891348954222 : Int) * 21583437856295593467323426805108750781250 ≤ (17497199916529429342156618303143795328009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (17497199916529429342156618303143795328009 : Int) * 1099511627776 < ((891348954222 : Int)+1) * 21583437856295593467323426805108750781250 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G037082P07LogArgument / pow2z q11EdgeS005G037082P07LogK)) = N3.frac (891348954222) 1099511627776 := root129_rdn_cert (891348954222 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P07LogDown = N3.frac (445674477111) (549755813888) := by simp only [q11EdgeS005G037082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (891348954222 : Int) * 549755813888 = (445674477111 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G037082P07LogArgument / pow2z q11EdgeS005G037082P07LogK)) = q11EdgeS005G037082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P07LogUp_exact : rup (q11EdgeS005G037082P07LogArgument / pow2z q11EdgeS005G037082P07LogK) = q11EdgeS005G037082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogArgument = N3.frac (17497199916529429342156618303143795328009) (10791718928147796733661713402554375390625) := by simp only [q11EdgeS005G037082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10791718928147796733661713402554375390625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21583437856295593467323426805108750781250 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17497199916529429342156618303143795328009 : Int) * 1 * (21583437856295593467323426805108750781250 : Int) = (17497199916529429342156618303143795328009 : Int) * 10791718928147796733661713402554375390625 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P07LogArgument / pow2z q11EdgeS005G037082P07LogK) = N3.frac (17497199916529429342156618303143795328009) (21583437856295593467323426805108750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (21583437856295593467323426805108750781250 : Nat) := by decide +kernel
  have hInt17 : ((891348954223 : Int)-1) * 21583437856295593467323426805108750781250 < (17497199916529429342156618303143795328009 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (17497199916529429342156618303143795328009 : Int) * 1099511627776 ≤ (891348954223 : Int) * 21583437856295593467323426805108750781250 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G037082P07LogArgument / pow2z q11EdgeS005G037082P07LogK)) = N3.frac (891348954223) 1099511627776 := root129_rup_cert (891348954223 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G037082P07LogUp = N3.frac (891348954223) (1099511627776) := by simp only [q11EdgeS005G037082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (891348954223 : Int) * 1099511627776 = (891348954223 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G037082P07LogArgument / pow2z q11EdgeS005G037082P07LogK)) = q11EdgeS005G037082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G037082P07LogY_exact : logCoordinate q11EdgeS005G037082P07LogDown = q11EdgeS005G037082P07LogY := by
  have hBridge1 : q11EdgeS005G037082P07LogDown = N3.frac (445674477111) (549755813888) := by simp only [q11EdgeS005G037082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((445674477111 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-104081336777 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G037082P07LogDown - (1 : Rat)) = N3.frac (-104081336777) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((445674477111 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (995430290999 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G037082P07LogDown + (1 : Rat)) = N3.frac (995430290999) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-104081336777 : Int) * 549755813888 * (995430290999 : Int) = (-104081336777 : Int) * 549755813888 * (995430290999 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G037082P07LogDown - (1 : Rat)) / (q11EdgeS005G037082P07LogDown + (1 : Rat))) = N3.frac (-104081336777) (995430290999) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G037082P07LogDown = ((q11EdgeS005G037082P07LogDown - (1 : Rat)) / (q11EdgeS005G037082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G037082P07LogDown = N3.frac (-104081336777) (995430290999) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-104081336777 : Int) * 995430290999 = (-104081336777 : Int) * 995430290999 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G037082P07LogDown = q11EdgeS005G037082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G037082P07LogH0 : Rat := ((302001626771405202379326620287476949253914008759090358737385737501984945934522159126733514829287556429904107357309841880068 : Rat) / 300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315)
def q11EdgeS005G037082P07LogH1 : Rat := ((101891484259420116209224327647216564634117491528341826207242930115949058160989955989258372001894857 : Rat) / 303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315)
def q11EdgeS005G037082P07LogH2 : Rat := ((61775002076210413835556628040963969704776957959961757026987903617464467488 : Rat) / 306461319448140834120293617463166454405496292149930695673981794954475010315)
def q11EdgeS005G037082P07LogH3 : Rat := ((8912425803700438361859961254808118512059882668365 : Rat) / 61856302798782075849827712530611434235348984668063)
def q11EdgeS005G037082P07LogH4 : Rat := ((999744766237225241757052 : Rat) / 8917933178145184383762009)
def q11EdgeS005G037082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P07LogP1 : Rat := ((10832924665287292747729 : Rat) / 990881464238353820418001)
def q11EdgeS005G037082P07LogP2 : Rat := ((117352256803789803610980750794467678834657441 : Rat) / 981846076171144061108376389374784670402364836001)
def q11EdgeS005G037082P07LogP3 : Rat := ((1271268157256903081322259448021559209685529068618971697899345701489 : Rat) / 972893077613145505143789261787830013985702514761684748171370777633254001)
def q11EdgeS005G037082P07LogP4 : Rat := ((13771552176942630253169123345588152869713019339198357309243397303449902850037039816668481 : Rat) / 964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001)
def q11EdgeS005G037082P07LogP5 : Rat := ((149186187256892730624938130550678660510200840358753436092429043084472608757378996594460315351339931321158629649 : Rat) / 955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001)
def q11EdgeS005G037082P07LogP6 : Rat := ((1616122727655362062506338976317281196786645159889768310959486953364345142526406194185824352769063920305519644393426204452741496817121 : Rat) / 946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001)
theorem q11EdgeS005G037082P07LogH6_exact : hsum (q11EdgeS005G037082P07LogY ^ 2) 6 0 = q11EdgeS005G037082P07LogH6 := by
  have hBridge1 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge8 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G037082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G037082P07LogH5_exact : hsum (q11EdgeS005G037082P07LogY ^ 2) 5 1 = q11EdgeS005G037082P07LogH5 := by
  have hBridge1 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge8 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10832924665287292747729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 990881464238353820418001 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH6)) = q11EdgeS005G037082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 5 0 q11EdgeS005G037082P07LogH6 q11EdgeS005G037082P07LogH5 q11EdgeS005G037082P07LogH6_exact hBridge32
theorem q11EdgeS005G037082P07LogH4_exact : hsum (q11EdgeS005G037082P07LogY ^ 2) 4 2 = q11EdgeS005G037082P07LogH4 := by
  have hBridge1 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge8 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogH4 = N3.frac (999744766237225241757052) (8917933178145184383762009) := by simp only [q11EdgeS005G037082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10832924665287292747729 : Int) * (1 : Int) * (990881464238353820418001 : Int) = (984811333207935704339 : Int) * 990881464238353820418001 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH5) = N3.frac (984811333207935704339) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (8917933178145184383762009 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 990881464238353820418001 + (984811333207935704339 : Int) * 9) * (8917933178145184383762009 : Int) = (999744766237225241757052 : Int) * 9 * 990881464238353820418001 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH5)) = N3.frac (999744766237225241757052) (8917933178145184383762009) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8917933178145184383762009 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8917933178145184383762009 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (999744766237225241757052 : Int) * 8917933178145184383762009 = (999744766237225241757052 : Int) * 8917933178145184383762009 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH5)) = q11EdgeS005G037082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 4 1 q11EdgeS005G037082P07LogH5 q11EdgeS005G037082P07LogH4 q11EdgeS005G037082P07LogH5_exact hBridge32
theorem q11EdgeS005G037082P07LogH3_exact : hsum (q11EdgeS005G037082P07LogY ^ 2) 3 3 = q11EdgeS005G037082P07LogH3 := by
  have hBridge1 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge8 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogH3 = N3.frac (8912425803700438361859961254808118512059882668365) (61856302798782075849827712530611434235348984668063) := by simp only [q11EdgeS005G037082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P07LogH4 = N3.frac (999744766237225241757052) (8917933178145184383762009) := by simp only [q11EdgeS005G037082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8917933178145184383762009 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (8836614685540296549975387504373062033621283524009 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10832924665287292747729 : Int) * (999744766237225241757052 : Int) * (8836614685540296549975387504373062033621283524009 : Int) = (10830159737163115983510535776436639776942734908 : Int) * 990881464238353820418001 * 8917933178145184383762009 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH4) = N3.frac (10830159737163115983510535776436639776942734908) (8836614685540296549975387504373062033621283524009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (8836614685540296549975387504373062033621283524009 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61856302798782075849827712530611434235348984668063 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 8836614685540296549975387504373062033621283524009 + (10830159737163115983510535776436639776942734908 : Int) * 7) * (61856302798782075849827712530611434235348984668063 : Int) = (8912425803700438361859961254808118512059882668365 : Int) * 7 * 8836614685540296549975387504373062033621283524009 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH4)) = N3.frac (8912425803700438361859961254808118512059882668365) (61856302798782075849827712530611434235348984668063) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61856302798782075849827712530611434235348984668063 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61856302798782075849827712530611434235348984668063 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8912425803700438361859961254808118512059882668365 : Int) * 61856302798782075849827712530611434235348984668063 = (8912425803700438361859961254808118512059882668365 : Int) * 61856302798782075849827712530611434235348984668063 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH4)) = q11EdgeS005G037082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 3 2 q11EdgeS005G037082P07LogH4 q11EdgeS005G037082P07LogH3 q11EdgeS005G037082P07LogH4_exact hBridge32
theorem q11EdgeS005G037082P07LogH2_exact : hsum (q11EdgeS005G037082P07LogY ^ 2) 2 4 = q11EdgeS005G037082P07LogH2 := by
  have hBridge1 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge8 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogH2 = N3.frac (61775002076210413835556628040963969704776957959961757026987903617464467488) (306461319448140834120293617463166454405496292149930695673981794954475010315) := by simp only [q11EdgeS005G037082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P07LogH3 = N3.frac (8912425803700438361859961254808118512059882668365) (61856302798782075849827712530611434235348984668063) := by simp only [q11EdgeS005G037082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61856302798782075849827712530611434235348984668063 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61292263889628166824058723492633290881099258429986139134796358990895002063 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10832924665287292747729 : Int) * (8912425803700438361859961254808118512059882668365 : Int) * (61292263889628166824058723492633290881099258429986139134796358990895002063 : Int) = (96547637316449402299580909666135764735539905995123578438308925313893085 : Int) * 990881464238353820418001 * 61856302798782075849827712530611434235348984668063 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH3) = N3.frac (96547637316449402299580909666135764735539905995123578438308925313893085) (61292263889628166824058723492633290881099258429986139134796358990895002063) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61292263889628166824058723492633290881099258429986139134796358990895002063 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (306461319448140834120293617463166454405496292149930695673981794954475010315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61292263889628166824058723492633290881099258429986139134796358990895002063 + (96547637316449402299580909666135764735539905995123578438308925313893085 : Int) * 5) * (306461319448140834120293617463166454405496292149930695673981794954475010315 : Int) = (61775002076210413835556628040963969704776957959961757026987903617464467488 : Int) * 5 * 61292263889628166824058723492633290881099258429986139134796358990895002063 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH3)) = N3.frac (61775002076210413835556628040963969704776957959961757026987903617464467488) (306461319448140834120293617463166454405496292149930695673981794954475010315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (306461319448140834120293617463166454405496292149930695673981794954475010315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (306461319448140834120293617463166454405496292149930695673981794954475010315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (61775002076210413835556628040963969704776957959961757026987903617464467488 : Int) * 306461319448140834120293617463166454405496292149930695673981794954475010315 = (61775002076210413835556628040963969704776957959961757026987903617464467488 : Int) * 306461319448140834120293617463166454405496292149930695673981794954475010315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH3)) = q11EdgeS005G037082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 2 3 q11EdgeS005G037082P07LogH3 q11EdgeS005G037082P07LogH2 q11EdgeS005G037082P07LogH3_exact hBridge32
theorem q11EdgeS005G037082P07LogH1_exact : hsum (q11EdgeS005G037082P07LogY ^ 2) 1 5 = q11EdgeS005G037082P07LogH1 := by
  have hBridge1 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge8 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogH1 = N3.frac (101891484259420116209224327647216564634117491528341826207242930115949058160989955989258372001894857) (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315) := by simp only [q11EdgeS005G037082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P07LogH2 = N3.frac (61775002076210413835556628040963969704776957959961757026987903617464467488) (306461319448140834120293617463166454405496292149930695673981794954475010315) := by simp only [q11EdgeS005G037082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (306461319448140834120293617463166454405496292149930695673981794954475010315 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10832924665287292747729 : Int) * (61775002076210413835556628040963969704776957959961757026987903617464467488 : Int) * (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 : Int) = (669203943689553511856497819563570479421257625434510685343797663298315583450552577296651306334752 : Int) * 990881464238353820418001 * 306461319448140834120293617463166454405496292149930695673981794954475010315 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH2) = N3.frac (669203943689553511856497819563570479421257625434510685343797663298315583450552577296651306334752) (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 + (669203943689553511856497819563570479421257625434510685343797663298315583450552577296651306334752 : Int) * 3) * (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 : Int) = (101891484259420116209224327647216564634117491528341826207242930115949058160989955989258372001894857 : Int) * 3 * 303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH2)) = N3.frac (101891484259420116209224327647216564634117491528341826207242930115949058160989955989258372001894857) (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (101891484259420116209224327647216564634117491528341826207242930115949058160989955989258372001894857 : Int) * 303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 = (101891484259420116209224327647216564634117491528341826207242930115949058160989955989258372001894857 : Int) * 303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH2)) = q11EdgeS005G037082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 1 4 q11EdgeS005G037082P07LogH2 q11EdgeS005G037082P07LogH1 q11EdgeS005G037082P07LogH2_exact hBridge32
theorem q11EdgeS005G037082P07LogH0_exact : hsum (q11EdgeS005G037082P07LogY ^ 2) 0 6 = q11EdgeS005G037082P07LogH0 := by
  have hBridge1 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge6 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge8 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G037082P07LogH0 = N3.frac (302001626771405202379326620287476949253914008759090358737385737501984945934522159126733514829287556429904107357309841880068) (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315) := by simp only [q11EdgeS005G037082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G037082P07LogH1 = N3.frac (101891484259420116209224327647216564634117491528341826207242930115949058160989955989258372001894857) (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315) := by simp only [q11EdgeS005G037082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (10832924665287292747729 : Int) * (101891484259420116209224327647216564634117491528341826207242930115949058160989955989258372001894857 : Int) * (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 : Int) = (1103782773016604119963147477325498290167019503097762255351783542230172466030127764538961929211997041233289520862083529753 : Int) * 990881464238353820418001 * 303666840947191688092103489482958982464088701708721946565697397357952227732618210235885162086680315 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH1) = N3.frac (1103782773016604119963147477325498290167019503097762255351783542230172466030127764538961929211997041233289520862083529753) (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 + (1103782773016604119963147477325498290167019503097762255351783542230172466030127764538961929211997041233289520862083529753 : Int) * 1) * (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 : Int) = (302001626771405202379326620287476949253914008759090358737385737501984945934522159126733514829287556429904107357309841880068 : Int) * 1 * 300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH1)) = N3.frac (302001626771405202379326620287476949253914008759090358737385737501984945934522159126733514829287556429904107357309841880068) (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (302001626771405202379326620287476949253914008759090358737385737501984945934522159126733514829287556429904107357309841880068 : Int) * 300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 = (302001626771405202379326620287476949253914008759090358737385737501984945934522159126733514829287556429904107357309841880068 : Int) * 300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G037082P07LogY ^ 2) * q11EdgeS005G037082P07LogH1)) = q11EdgeS005G037082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 0 5 q11EdgeS005G037082P07LogH1 q11EdgeS005G037082P07LogH0 q11EdgeS005G037082P07LogH1_exact hBridge32
theorem q11EdgeS005G037082P07LogP0_exact : (q11EdgeS005G037082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P07LogP0 := by
  have hBridge1 : q11EdgeS005G037082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G037082P07LogP1_exact : (q11EdgeS005G037082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P07LogP1 := by
  have hBridge1 : q11EdgeS005G037082P07LogP1 = N3.frac (10832924665287292747729) (990881464238353820418001) := by simp only [q11EdgeS005G037082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge10 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (10832924665287292747729 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 1 * 990881464238353820418001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P07LogP0 * (q11EdgeS005G037082P07LogY ^ 2)) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (10832924665287292747729 : Int) * 990881464238353820418001 = (10832924665287292747729 : Int) * 990881464238353820418001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P07LogP0 * (q11EdgeS005G037082P07LogY ^ 2)) = q11EdgeS005G037082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 0 q11EdgeS005G037082P07LogP0 q11EdgeS005G037082P07LogP1 q11EdgeS005G037082P07LogP0_exact hBridge19
theorem q11EdgeS005G037082P07LogP2_exact : (q11EdgeS005G037082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P07LogP2 := by
  have hBridge1 : q11EdgeS005G037082P07LogP2 = N3.frac (117352256803789803610980750794467678834657441) (981846076171144061108376389374784670402364836001) := by simp only [q11EdgeS005G037082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P07LogP1 = N3.frac (10832924665287292747729) (990881464238353820418001) := by simp only [q11EdgeS005G037082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge10 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge9.trans hBridge8
  have hInt11 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (981846076171144061108376389374784670402364836001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (10832924665287292747729 : Int) * (10832924665287292747729 : Int) * (981846076171144061108376389374784670402364836001 : Int) = (117352256803789803610980750794467678834657441 : Int) * 990881464238353820418001 * 990881464238353820418001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P07LogP1 * (q11EdgeS005G037082P07LogY ^ 2)) = N3.frac (117352256803789803610980750794467678834657441) (981846076171144061108376389374784670402364836001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (981846076171144061108376389374784670402364836001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (981846076171144061108376389374784670402364836001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117352256803789803610980750794467678834657441 : Int) * 981846076171144061108376389374784670402364836001 = (117352256803789803610980750794467678834657441 : Int) * 981846076171144061108376389374784670402364836001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P07LogP1 * (q11EdgeS005G037082P07LogY ^ 2)) = q11EdgeS005G037082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 1 q11EdgeS005G037082P07LogP1 q11EdgeS005G037082P07LogP2 q11EdgeS005G037082P07LogP1_exact hBridge19
theorem q11EdgeS005G037082P07LogP3_exact : (q11EdgeS005G037082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P07LogP3 := by
  have hBridge1 : q11EdgeS005G037082P07LogP3 = N3.frac (1271268157256903081322259448021559209685529068618971697899345701489) (972893077613145505143789261787830013985702514761684748171370777633254001) := by simp only [q11EdgeS005G037082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P07LogP2 = N3.frac (117352256803789803610980750794467678834657441) (981846076171144061108376389374784670402364836001) := by simp only [q11EdgeS005G037082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge10 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge9.trans hBridge8
  have hInt11 : (981846076171144061108376389374784670402364836001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (972893077613145505143789261787830013985702514761684748171370777633254001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117352256803789803610980750794467678834657441 : Int) * (10832924665287292747729 : Int) * (972893077613145505143789261787830013985702514761684748171370777633254001 : Int) = (1271268157256903081322259448021559209685529068618971697899345701489 : Int) * 981846076171144061108376389374784670402364836001 * 990881464238353820418001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P07LogP2 * (q11EdgeS005G037082P07LogY ^ 2)) = N3.frac (1271268157256903081322259448021559209685529068618971697899345701489) (972893077613145505143789261787830013985702514761684748171370777633254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (972893077613145505143789261787830013985702514761684748171370777633254001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (972893077613145505143789261787830013985702514761684748171370777633254001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1271268157256903081322259448021559209685529068618971697899345701489 : Int) * 972893077613145505143789261787830013985702514761684748171370777633254001 = (1271268157256903081322259448021559209685529068618971697899345701489 : Int) * 972893077613145505143789261787830013985702514761684748171370777633254001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P07LogP2 * (q11EdgeS005G037082P07LogY ^ 2)) = q11EdgeS005G037082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 2 q11EdgeS005G037082P07LogP2 q11EdgeS005G037082P07LogP3 q11EdgeS005G037082P07LogP2_exact hBridge19
theorem q11EdgeS005G037082P07LogP4_exact : (q11EdgeS005G037082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P07LogP4 := by
  have hBridge1 : q11EdgeS005G037082P07LogP4 = N3.frac (13771552176942630253169123345588152869713019339198357309243397303449902850037039816668481) (964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001) := by simp only [q11EdgeS005G037082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P07LogP3 = N3.frac (1271268157256903081322259448021559209685529068618971697899345701489) (972893077613145505143789261787830013985702514761684748171370777633254001) := by simp only [q11EdgeS005G037082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge10 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge9.trans hBridge8
  have hInt11 : (972893077613145505143789261787830013985702514761684748171370777633254001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1271268157256903081322259448021559209685529068618971697899345701489 : Int) * (10832924665287292747729 : Int) * (964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001 : Int) = (13771552176942630253169123345588152869713019339198357309243397303449902850037039816668481 : Int) * 972893077613145505143789261787830013985702514761684748171370777633254001 * 990881464238353820418001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P07LogP3 * (q11EdgeS005G037082P07LogY ^ 2)) = N3.frac (13771552176942630253169123345588152869713019339198357309243397303449902850037039816668481) (964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13771552176942630253169123345588152869713019339198357309243397303449902850037039816668481 : Int) * 964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001 = (13771552176942630253169123345588152869713019339198357309243397303449902850037039816668481 : Int) * 964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P07LogP3 * (q11EdgeS005G037082P07LogY ^ 2)) = q11EdgeS005G037082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 3 q11EdgeS005G037082P07LogP3 q11EdgeS005G037082P07LogP4 q11EdgeS005G037082P07LogP3_exact hBridge19
theorem q11EdgeS005G037082P07LogP5_exact : (q11EdgeS005G037082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P07LogP5 := by
  have hBridge1 : q11EdgeS005G037082P07LogP5 = N3.frac (149186187256892730624938130550678660510200840358753436092429043084472608757378996594460315351339931321158629649) (955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001) := by simp only [q11EdgeS005G037082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P07LogP4 = N3.frac (13771552176942630253169123345588152869713019339198357309243397303449902850037039816668481) (964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001) := by simp only [q11EdgeS005G037082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge10 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge9.trans hBridge8
  have hInt11 : (964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13771552176942630253169123345588152869713019339198357309243397303449902850037039816668481 : Int) * (10832924665287292747729 : Int) * (955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001 : Int) = (149186187256892730624938130550678660510200840358753436092429043084472608757378996594460315351339931321158629649 : Int) * 964021717292672025689217426930028515759011751456260147827610785263340405500375270590111625672001 * 990881464238353820418001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P07LogP4 * (q11EdgeS005G037082P07LogY ^ 2)) = N3.frac (149186187256892730624938130550678660510200840358753436092429043084472608757378996594460315351339931321158629649) (955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (149186187256892730624938130550678660510200840358753436092429043084472608757378996594460315351339931321158629649 : Int) * 955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001 = (149186187256892730624938130550678660510200840358753436092429043084472608757378996594460315351339931321158629649 : Int) * 955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P07LogP4 * (q11EdgeS005G037082P07LogY ^ 2)) = q11EdgeS005G037082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 4 q11EdgeS005G037082P07LogP4 q11EdgeS005G037082P07LogP5 q11EdgeS005G037082P07LogP4_exact hBridge19
theorem q11EdgeS005G037082P07LogP6_exact : (q11EdgeS005G037082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P07LogP6 := by
  have hBridge1 : q11EdgeS005G037082P07LogP6 = N3.frac (1616122727655362062506338976317281196786645159889768310959486953364345142526406194185824352769063920305519644393426204452741496817121) (946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001) := by simp only [q11EdgeS005G037082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G037082P07LogP5 = N3.frac (149186187256892730624938130550678660510200840358753436092429043084472608757378996594460315351339931321158629649) (955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001) := by simp only [q11EdgeS005G037082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge8 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge10 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge9.trans hBridge8
  have hInt11 : (955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (149186187256892730624938130550678660510200840358753436092429043084472608757378996594460315351339931321158629649 : Int) * (10832924665287292747729 : Int) * (946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001 : Int) = (1616122727655362062506338976317281196786645159889768310959486953364345142526406194185824352769063920305519644393426204452741496817121 : Int) * 955231250788535232569407850190956987186498378590452687244552234792872296725371528133950961587541458376732755036342090001 * 990881464238353820418001 := by decide +kernel
  have hBridge15 : (q11EdgeS005G037082P07LogP5 * (q11EdgeS005G037082P07LogY ^ 2)) = N3.frac (1616122727655362062506338976317281196786645159889768310959486953364345142526406194185824352769063920305519644393426204452741496817121) (946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1616122727655362062506338976317281196786645159889768310959486953364345142526406194185824352769063920305519644393426204452741496817121 : Int) * 946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001 = (1616122727655362062506338976317281196786645159889768310959486953364345142526406194185824352769063920305519644393426204452741496817121 : Int) * 946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G037082P07LogP5 * (q11EdgeS005G037082P07LogY ^ 2)) = q11EdgeS005G037082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07LogY ^ 2) 5 q11EdgeS005G037082P07LogP5 q11EdgeS005G037082P07LogP6 q11EdgeS005G037082P07LogP5_exact hBridge19
def q11EdgeS005G037082P07LogPositive : QI := ⟨((8302374321 : Rat) / 17179869184), ((531351956547 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P07LogPositive_exact : logPos q11EdgeS005G037082P07LogArgument q11EdgeS005G037082P07LogK = q11EdgeS005G037082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G037082P07LogArgument q11EdgeS005G037082P07LogK q11EdgeS005G037082P07LogDown q11EdgeS005G037082P07LogUp q11EdgeS005G037082P07LogY q11EdgeS005G037082P07LogH0 q11EdgeS005G037082P07LogP6 q11EdgeS005G037082P07LogPositive
    q11EdgeS005G037082P07LogDown_exact q11EdgeS005G037082P07LogUp_exact q11EdgeS005G037082P07LogY_exact q11EdgeS005G037082P07LogH0_exact q11EdgeS005G037082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P07LogDown = N3.frac (445674477111) (549755813888) := by simp only [q11EdgeS005G037082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P07LogUp = N3.frac (891348954223) (1099511627776) := by simp only [q11EdgeS005G037082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P07LogY = N3.frac (-104081336777) (995430290999) := by simp only [q11EdgeS005G037082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G037082P07LogH0 = N3.frac (302001626771405202379326620287476949253914008759090358737385737501984945934522159126733514829287556429904107357309841880068) (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315) := by simp only [q11EdgeS005G037082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G037082P07LogP6 = N3.frac (1616122727655362062506338976317281196786645159889768310959486953364345142526406194185824352769063920305519644393426204452741496817121) (946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001) := by simp only [q11EdgeS005G037082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (445674477111 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G037082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (995430290999 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-104081336777 : Int) * 1 < (0 : Int) * 995430290999 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G037082P07LogY) = N3.frac (104081336777) (995430290999) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-104081336777) (995430290999))
  have hInt18 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-104081336777 : Int) * (302001626771405202379326620287476949253914008759090358737385737501984945934522159126733514829287556429904107357309841880068 : Int) * (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 : Int) = (-31432733023196484062372535668622088910921162831053011487919589445500613863795137834638735180880001823756241191671729125455976351660836 : Int) * 995430290999 * 300897843998388598259363472810151450963746989255992596482033953959754773468492031362194552900075559388670817836447758350315 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0) = N3.frac (-31432733023196484062372535668622088910921162831053011487919589445500613863795137834638735180880001823756241191671729125455976351660836) (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-31432733023196484062372535668622088910921162831053011487919589445500613863795137834638735180880001823756241191671729125455976351660836 : Int) * (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 : Int) = (-62865466046392968124745071337244177821842325662106022975839178891001227727590275669277470361760003647512482383343458250911952703321672 : Int) * 1 * 299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) = N3.frac (-62865466046392968124745071337244177821842325662106022975839178891001227727590275669277470361760003647512482383343458250911952703321672) (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (942195615206288287502806833475211756263752703482368876756138577717045407404341961937663264409398560000130341804328980628145500488770026613082951961475782999 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (104081336777 : Int) * (1616122727655362062506338976317281196786645159889768310959486953364345142526406194185824352769063920305519644393426204452741496817121 : Int) * (942195615206288287502806833475211756263752703482368876756138577717045407404341961937663264409398560000130341804328980628145500488770026613082951961475782999 : Int) = (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017 : Int) * 995430290999 * 946520940467577963672068335158673431004634132550597167721400166719225151217606645133607724475537551955615422754183191769979685780468183782508001 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) = N3.frac (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017) (942195615206288287502806833475211756263752703482368876756138577717045407404341961937663264409398560000130341804328980628145500488770026613082951961475782999) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (995430290999 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-104081336777 : Int) * (-104081336777 : Int) * (990881464238353820418001 : Int) = (10832924665287292747729 : Int) * 995430290999 * 995430290999 := by decide +kernel
  have hBridge37 : (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) = N3.frac (10832924665287292747729) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G037082P07LogY ^ 2) = (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogY) := pow_two q11EdgeS005G037082P07LogY
  have hBridge39 : (q11EdgeS005G037082P07LogY ^ 2) = N3.frac (10832924665287292747729) (990881464238353820418001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 990881464238353820418001 - (10832924665287292747729 : Int) * 1) * (990881464238353820418001 : Int) = (980048539573066527670272 : Int) * 1 * 990881464238353820418001 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2)) = N3.frac (980048539573066527670272) (990881464238353820418001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (942195615206288287502806833475211756263752703482368876756138577717045407404341961937663264409398560000130341804328980628145500488770026613082951961475782999 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (990881464238353820418001 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (931894954140497542725974056254146065455547498581871873632027703963308689677797283763905120495167546641189537118174633947737066414491673353405077634813001728 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (980048539573066527670272 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017 : Int) * 990881464238353820418001 * (931894954140497542725974056254146065455547498581871873632027703963308689677797283763905120495167546641189537118174633947737066414491673353405077634813001728 : Int) = (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017 : Int) * 942195615206288287502806833475211756263752703482368876756138577717045407404341961937663264409398560000130341804328980628145500488770026613082951961475782999 * (980048539573066527670272 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))) = N3.frac (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017) (931894954140497542725974056254146065455547498581871873632027703963308689677797283763905120495167546641189537118174633947737066414491673353405077634813001728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (931894954140497542725974056254146065455547498581871873632027703963308689677797283763905120495167546641189537118174633947737066414491673353405077634813001728 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017 : Int) * (465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864 : Int) = (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017 : Int) * 1 * 931894954140497542725974056254146065455547498581871873632027703963308689677797283763905120495167546641189537118174633947737066414491673353405077634813001728 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2)))) = N3.frac (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017) (465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G037082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G037082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G037082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G037082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((891348954223 : Int) * 549755813888 - (445674477111 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G037082P07LogUp - q11EdgeS005G037082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (891348954222 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (445674477111 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (891348954222 : Int) = (1 : Int) * 1099511627776 * (445674477111 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P07LogUp - q11EdgeS005G037082P07LogDown) / q11EdgeS005G037082P07LogDown) = N3.frac (1) (891348954222) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-62865466046392968124745071337244177821842325662106022975839178891001227727590275669277470361760003647512482383343458250911952703321672 : Int) * 465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864 - (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017 : Int) * 299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685) * (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) = (-10268534698075600023810086081966213964304875163035373402362359647019609211482706953912496983151738605319636600438935299179970575396323454006883030198953319249 : Int) * 299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 * 465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) = N3.frac (-10268534698075600023810086081966213964304875163035373402362359647019609211482706953912496983151738605319636600438935299179970575396323454006883030198953319249) (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G037082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-10268534698075600023810086081966213964304875163035373402362359647019609211482706953912496983151738605319636600438935299179970575396323454006883030198953319249 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720) * (4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 : Int) = (2254804058461378448965395200935885769472029546157959021610126168800278709829724698527079568841367717409378722335139795106579690943702159965607861296462277817610405992009599 : Int) * 48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) + ((q11EdgeS005G037082P07LogK : Rat) * L2.lo)) = N3.frac (2254804058461378448965395200935885769472029546157959021610126168800278709829724698527079568841367717409378722335139795106579690943702159965607861296462277817610405992009599) (4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-62865466046392968124745071337244177821842325662106022975839178891001227727590275669277470361760003647512482383343458250911952703321672 : Int) * 465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864 + (168208213890061590417591591691400371447760425102483987769476821596252099963354947712553643779924994396358678840101472670542644711145844380559017 : Int) * 299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685) * (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) = (-10268534698040276298893173147978519730049681085031343713090838009588019078947494012920192444132102340125852351615699976623549266135509498617542402879035925679 : Int) * 299522828412287668052401886615920283114104744514502836820700642465557262488420347336581958160574913451352298742754511683115292633314685 * 465947477070248771362987028127073032727773749290935936816013851981654344838898641881952560247583773320594768559087316973868533207245836676702538817406500864 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) = N3.frac (-10268534698040276298893173147978519730049681085031343713090838009588019078947494012920192444132102340125852351615699976623549266135509498617542402879035925679) (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (891348954222 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-10268534698040276298893173147978519730049681085031343713090838009588019078947494012920192444132102340125852351615699976623549266135509498617542402879035925679 : Int) * 891348954222 + (1 : Int) * 48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720) * (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) = (-10268534697985388160122562155388475138379747101930836367426487072762669366939141703637928850723608250964324476636218862593701690897731147801220001080570143919 : Int) * 48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 * 891348954222 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) + ((q11EdgeS005G037082P07LogUp - q11EdgeS005G037082P07LogDown) / q11EdgeS005G037082P07LogDown)) = N3.frac (-10268534697985388160122562155388475138379747101930836367426487072762669366939141703637928850723608250964324476636218862593701690897731147801220001080570143919) (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G037082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-10268534697985388160122562155388475138379747101930836367426487072762669366939141703637928850723608250964324476636218862593701690897731147801220001080570143919 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720) * (4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 : Int) = (2254804058469981722713454322227057315160491011903682717686737574929399357060754848438258333054568735909984986700213259765787162333214839493645812299073818438514734011707521 : Int) * 48924485092376120993113637953342668436416243675548273365681454458073706208084357397605018825996296198662450698704168282256195986760812851053766575827682590720 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) + ((q11EdgeS005G037082P07LogUp - q11EdgeS005G037082P07LogDown) / q11EdgeS005G037082P07LogDown)) + ((q11EdgeS005G037082P07LogK : Rat) * L2.hi)) = N3.frac (2254804058469981722713454322227057315160491011903682717686737574929399357060754848438258333054568735909984986700213259765787162333214839493645812299073818438514734011707521) (4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (531351956544 : Int) * 4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 ≤ (2254804058461378448965395200935885769472029546157959021610126168800278709829724698527079568841367717409378722335139795106579690943702159965607861296462277817610405992009599 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (2254804058461378448965395200935885769472029546157959021610126168800278709829724698527079568841367717409378722335139795106579690943702159965607861296462277817610405992009599 : Int) * 1099511627776 < ((531351956544 : Int)+1) * 4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) + ((q11EdgeS005G037082P07LogK : Rat) * L2.lo))) = N3.frac (531351956544) 1099511627776 := root129_rdn_cert (531351956544 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((531351956547 : Int)-1) * 4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 < (2254804058469981722713454322227057315160491011903682717686737574929399357060754848438258333054568735909984986700213259765787162333214839493645812299073818438514734011707521 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (2254804058469981722713454322227057315160491011903682717686737574929399357060754848438258333054568735909984986700213259765787162333214839493645812299073818438514734011707521 : Int) * 1099511627776 ≤ (531351956547 : Int) * 4665802487599956607161868853887812465325950973086192452018876500899668331917224635849477655982617969385380811567704036927814100910264287095429093916672000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) + ((q11EdgeS005G037082P07LogUp - q11EdgeS005G037082P07LogDown) / q11EdgeS005G037082P07LogDown)) + ((q11EdgeS005G037082P07LogK : Rat) * L2.hi))) = N3.frac (531351956547) 1099511627776 := root129_rup_cert (531351956547 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G037082P07LogPositive.lo = N3.frac (8302374321) (17179869184) := by simp only [q11EdgeS005G037082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G037082P07LogPositive.hi = N3.frac (531351956547) (1099511627776) := by simp only [q11EdgeS005G037082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (531351956544 : Int) * 17179869184 = (8302374321 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) + ((q11EdgeS005G037082P07LogK : Rat) * L2.lo))) = q11EdgeS005G037082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (531351956547 : Int) * 1099511627776 = (531351956547 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G037082P07LogY * q11EdgeS005G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS005G037082P07LogY) * q11EdgeS005G037082P07LogP6) / ((1 : Rat) - (q11EdgeS005G037082P07LogY ^ 2))))) + ((q11EdgeS005G037082P07LogUp - q11EdgeS005G037082P07LogDown) / q11EdgeS005G037082P07LogDown)) + ((q11EdgeS005G037082P07LogK : Rat) * L2.hi))) = q11EdgeS005G037082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G037082P07LogValue : QI := ⟨((8302374321 : Rat) / 17179869184), ((531351956547 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G037082P07LogValue_exact : logI q11EdgeS005G037082P07LogArgument = q11EdgeS005G037082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G037082P07LogArgument q11EdgeS005G037082P07LogK q11EdgeS005G037082P07LogPositive q11EdgeS005G037082P07LogValue q11EdgeS005G037082P07LogK_exact q11EdgeS005G037082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P07LogArgument = N3.frac (17497199916529429342156618303143795328009) (10791718928147796733661713402554375390625) := by simp only [q11EdgeS005G037082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (10791718928147796733661713402554375390625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 10791718928147796733661713402554375390625 < (17497199916529429342156618303143795328009 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G037082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P07LogPositive.lo = N3.frac (8302374321) (17179869184) := by simp only [q11EdgeS005G037082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G037082P07LogPositive.hi = N3.frac (531351956547) (1099511627776) := by simp only [q11EdgeS005G037082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G037082P07LogValue.lo = N3.frac (8302374321) (17179869184) := by simp only [q11EdgeS005G037082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G037082P07LogValue.hi = N3.frac (531351956547) (1099511627776) := by simp only [q11EdgeS005G037082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8302374321 : Int) * 17179869184 = (8302374321 : Int) * 17179869184 := by decide +kernel
  have hBridge16 : q11EdgeS005G037082P07LogPositive.lo = q11EdgeS005G037082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (531351956547 : Int) * 1099511627776 = (531351956547 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G037082P07LogPositive.hi = q11EdgeS005G037082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G037082P07AtanMagnitude : Rat := ((131473182837208111997 : Rat) / 14560292276718750000)
def q11EdgeS005G037082P07AtanReduced : Rat := ((14560292276718750000 : Rat) / 131473182837208111997)
def q11EdgeS005G037082P07AtanRatio : Rat := ((14560292276718750000 : Rat) / 131473182837208111997)
def q11EdgeS005G037082P07AtanDown : Rat := ((30441969831 : Rat) / 274877906944)
def q11EdgeS005G037082P07AtanUp : Rat := ((121767879325 : Rat) / 1099511627776)
def q11EdgeS005G037082P07AtanIndex : Nat := 0
theorem q11EdgeS005G037082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G037082P07AtanArgument = q11EdgeS005G037082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G037082P07AtanArgument = N3.frac (-131473182837208111997) (14560292276718750000) := by simp only [q11EdgeS005G037082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (14560292276718750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-131473182837208111997 : Int) * 1 < (0 : Int) * 14560292276718750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G037082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G037082P07AtanArgument) = N3.frac (131473182837208111997) (14560292276718750000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-131473182837208111997) (14560292276718750000))
  have hBridge8 : q11EdgeS005G037082P07AtanMagnitude = N3.frac (131473182837208111997) (14560292276718750000) := by simp only [q11EdgeS005G037082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (14560292276718750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14560292276718750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (131473182837208111997 : Int) * 14560292276718750000 = (131473182837208111997 : Int) * 14560292276718750000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G037082P07AtanArgument) = q11EdgeS005G037082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G037082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G037082P07AtanMagnitude = q11EdgeS005G037082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G037082P07AtanMagnitude = N3.frac (131473182837208111997) (14560292276718750000) := by simp only [q11EdgeS005G037082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (14560292276718750000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 14560292276718750000 < (131473182837208111997 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (14560292276718750000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 14560292276718750000 * (131473182837208111997 : Int) = (14560292276718750000 : Int) * 1 * (131473182837208111997 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G037082P07AtanMagnitude) = N3.frac (14560292276718750000) (131473182837208111997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G037082P07AtanReduced = N3.frac (14560292276718750000) (131473182837208111997) := by simp only [q11EdgeS005G037082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (14560292276718750000 : Int) * 131473182837208111997 = (14560292276718750000 : Int) * 131473182837208111997 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G037082P07AtanMagnitude) = q11EdgeS005G037082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G037082P07AtanIndex_exact : atIdx q11EdgeS005G037082P07AtanReduced = q11EdgeS005G037082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G037082P07AtanReduced = N3.frac (14560292276718750000) (131473182837208111997) := by simp only [q11EdgeS005G037082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (131473182837208111997 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (14560292276718750000 : Int) * 8 < (1 : Int) * 131473182837208111997 := by decide +kernel
  have hBridge13 : q11EdgeS005G037082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G037082P07AtanIndex]
theorem q11EdgeS005G037082P07AtanRatio_exact : (q11EdgeS005G037082P07AtanReduced - (q11EdgeS005G037082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G037082P07AtanReduced * ((q11EdgeS005G037082P07AtanIndex : Rat) / 4)) = q11EdgeS005G037082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G037082P07AtanReduced = N3.frac (14560292276718750000) (131473182837208111997) := by simp only [q11EdgeS005G037082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G037082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G037082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G037082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G037082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((14560292276718750000 : Int) * 1 - (0 : Int) * 131473182837208111997) * (131473182837208111997 : Int) = (14560292276718750000 : Int) * 131473182837208111997 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G037082P07AtanReduced - ((q11EdgeS005G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (14560292276718750000) (131473182837208111997) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14560292276718750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 131473182837208111997 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G037082P07AtanReduced * ((q11EdgeS005G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G037082P07AtanReduced * ((q11EdgeS005G037082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (14560292276718750000 : Int) * 1 * (131473182837208111997 : Int) = (14560292276718750000 : Int) * 131473182837208111997 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G037082P07AtanReduced - ((q11EdgeS005G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P07AtanReduced * ((q11EdgeS005G037082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (14560292276718750000) (131473182837208111997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G037082P07AtanRatio = N3.frac (14560292276718750000) (131473182837208111997) := by simp only [q11EdgeS005G037082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (131473182837208111997 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (14560292276718750000 : Int) * 131473182837208111997 = (14560292276718750000 : Int) * 131473182837208111997 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G037082P07AtanReduced - ((q11EdgeS005G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G037082P07AtanReduced * ((q11EdgeS005G037082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G037082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G037082P07AtanDown_exact : rdn q11EdgeS005G037082P07AtanRatio = q11EdgeS005G037082P07AtanDown := by
  have hBridge1 : q11EdgeS005G037082P07AtanRatio = N3.frac (14560292276718750000) (131473182837208111997) := by simp only [q11EdgeS005G037082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (131473182837208111997 : Nat) := by decide +kernel
  have hInt3 : (121767879324 : Int) * 131473182837208111997 ≤ (14560292276718750000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (14560292276718750000 : Int) * 1099511627776 < ((121767879324 : Int)+1) * 131473182837208111997 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G037082P07AtanRatio) = N3.frac (121767879324) 1099511627776 := root129_rdn_cert (121767879324 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (121767879324 : Int) * 274877906944 = (30441969831 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G037082P07AtanRatio) = q11EdgeS005G037082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G037082P07AtanUp_exact : rup q11EdgeS005G037082P07AtanRatio = q11EdgeS005G037082P07AtanUp := by
  have hBridge1 : q11EdgeS005G037082P07AtanRatio = N3.frac (14560292276718750000) (131473182837208111997) := by simp only [q11EdgeS005G037082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (131473182837208111997 : Nat) := by decide +kernel
  have hInt3 : ((121767879325 : Int)-1) * 131473182837208111997 < (14560292276718750000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (14560292276718750000 : Int) * 1099511627776 ≤ (121767879325 : Int) * 131473182837208111997 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G037082P07AtanRatio) = N3.frac (121767879325) 1099511627776 := root129_rup_cert (121767879325 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G037082P07AtanUp = N3.frac (121767879325) (1099511627776) := by simp only [q11EdgeS005G037082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (121767879325 : Int) * 1099511627776 = (121767879325 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G037082P07AtanRatio) = q11EdgeS005G037082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G037082P07AtanH0 : Rat := ((134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931 : Rat) / (55 * 2 ^ 380))
def q11EdgeS005G037082P07AtanH1 : Rat := ((1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127 : Rat) / (165 * 2 ^ 304))
def q11EdgeS005G037082P07AtanH2 : Rat := ((4703774185700218447632511806001895479229267711857888253270106609389291 : Rat) / (55 * 2 ^ 228))
def q11EdgeS005G037082P07AtanH3 : Rat := ((62205845834921667087877979262608020334765669415 : Rat) / (77 * 2 ^ 152))
def q11EdgeS005G037082P07AtanH4 : Rat := ((822796079240333930093447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G037082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G037082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G037082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G037082P07AtanP1 : Rat := ((926713527191514168561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G037082P07AtanP2 : Rat := ((858797961479737270271951326053611120810721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G037082P07AtanP3 : Rat := ((795859688027769442321745851104325453421145108436655556569942481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G037082P07AtanP4 : Rat := ((737533938641752300280663277100158088019979792700830465331857694206673722292308539841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G037082P07AtanP5 : Rat := ((683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G037082P07AtanP6 : Rat := ((633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G037082P07AtanH6_exact : hsum (-q11EdgeS005G037082P07AtanDown ^ 2) 6 0 = q11EdgeS005G037082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge8 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (-926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G037082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G037082P07AtanH5_exact : hsum (-q11EdgeS005G037082P07AtanDown ^ 2) 5 1 = q11EdgeS005G037082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge8 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (-926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G037082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-926713527191514168561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH6)) = q11EdgeS005G037082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P07AtanDown ^ 2) 5 0 q11EdgeS005G037082P07AtanH6 q11EdgeS005G037082P07AtanH5 q11EdgeS005G037082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d3a2edb75e957db0 : q11EdgeS005G037082P07AtanH4 = N3.frac (822796079240333930093447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanH4_exact : hsum (-q11EdgeS005G037082P07AtanDown ^ 2) 4 2 = q11EdgeS005G037082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge8 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (-926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P07AtanH4 = N3.frac (822796079240333930093447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3a2edb75e957db0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G037082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-926713527191514168561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-926713527191514168561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH5) = N3.frac (-926713527191514168561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-926713527191514168561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822796079240333930093447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH5)) = N3.frac (822796079240333930093447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822796079240333930093447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822796079240333930093447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH5)) = q11EdgeS005G037082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P07AtanDown ^ 2) 4 1 q11EdgeS005G037082P07AtanH5 q11EdgeS005G037082P07AtanH4 q11EdgeS005G037082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_74db70176c411f58 : q11EdgeS005G037082P07AtanH3 = N3.frac (62205845834921667087877979262608020334765669415) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanH3_exact : hsum (-q11EdgeS005G037082P07AtanDown ^ 2) 3 3 = q11EdgeS005G037082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge8 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (-926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P07AtanH3 = N3.frac (62205845834921667087877979262608020334765669415) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_74db70176c411f58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P07AtanH4 = N3.frac (822796079240333930093447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d3a2edb75e957db0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-926713527191514168561 : Int) * (822796079240333930093447 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-84721806305795382669514770452823666582168863 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH4) = N3.frac (-84721806305795382669514770452823666582168863) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-84721806305795382669514770452823666582168863 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62205845834921667087877979262608020334765669415 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH4)) = N3.frac (62205845834921667087877979262608020334765669415) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62205845834921667087877979262608020334765669415 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62205845834921667087877979262608020334765669415 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH4)) = q11EdgeS005G037082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P07AtanDown ^ 2) 3 2 q11EdgeS005G037082P07AtanH4 q11EdgeS005G037082P07AtanH3 q11EdgeS005G037082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_de72c85aec5f3439 : q11EdgeS005G037082P07AtanH2 = N3.frac (4703774185700218447632511806001895479229267711857888253270106609389291) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanH2_exact : hsum (-q11EdgeS005G037082P07AtanDown ^ 2) 2 4 = q11EdgeS005G037082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge8 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (-926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P07AtanH2 = N3.frac (4703774185700218447632511806001895479229267711857888253270106609389291) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_de72c85aec5f3439
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P07AtanH3 = N3.frac (62205845834921667087877979262608020334765669415) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_74db70176c411f58
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-926713527191514168561 : Int) * (62205845834921667087877979262608020334765669415 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-8235285543658831245776569862711903866173941301850500680825758894545 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH3) = N3.frac (-8235285543658831245776569862711903866173941301850500680825758894545) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-8235285543658831245776569862711903866173941301850500680825758894545 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4703774185700218447632511806001895479229267711857888253270106609389291 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH3)) = N3.frac (4703774185700218447632511806001895479229267711857888253270106609389291) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4703774185700218447632511806001895479229267711857888253270106609389291 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4703774185700218447632511806001895479229267711857888253270106609389291 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH3)) = q11EdgeS005G037082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P07AtanDown ^ 2) 2 3 q11EdgeS005G037082P07AtanH3 q11EdgeS005G037082P07AtanH2 q11EdgeS005G037082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1cebdca4aa274e5c : q11EdgeS005G037082P07AtanH1 = N3.frac (1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanH1_exact : hsum (-q11EdgeS005G037082P07AtanDown ^ 2) 1 5 = q11EdgeS005G037082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge8 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (-926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P07AtanH1 = N3.frac (1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1cebdca4aa274e5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P07AtanH2 = N3.frac (4703774185700218447632511806001895479229267711857888253270106609389291) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_de72c85aec5f3439
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-926713527191514168561 : Int) * (4703774185700218447632511806001895479229267711857888253270106609389291 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-4359051166742641804549061967203570945640379465177661196893156169067434235292377861842280251 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH2) = N3.frac (-4359051166742641804549061967203570945640379465177661196893156169067434235292377861842280251) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-4359051166742641804549061967203570945640379465177661196893156169067434235292377861842280251 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH2)) = N3.frac (1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH2)) = q11EdgeS005G037082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P07AtanDown ^ 2) 1 4 q11EdgeS005G037082P07AtanH2 q11EdgeS005G037082P07AtanH1 q11EdgeS005G037082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8ead2f8a512255a1 : q11EdgeS005G037082P07AtanH0 = N3.frac (134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanH0_exact : hsum (-q11EdgeS005G037082P07AtanDown ^ 2) 0 6 = q11EdgeS005G037082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge8 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (-926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G037082P07AtanH0 = N3.frac (134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8ead2f8a512255a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G037082P07AtanH1 = N3.frac (1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1cebdca4aa274e5c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-926713527191514168561 : Int) * (1779514505674119830502585019898642068888371048030490916969124126924653241085859167855862850127 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-549700054747242447247370240853940197005740459840371969330381611434381787191679286209594630938573159586773386085749 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH1) = N3.frac (-549700054747242447247370240853940197005740459840371969330381611434381787191679286209594630938573159586773386085749) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-549700054747242447247370240853940197005740459840371969330381611434381787191679286209594630938573159586773386085749 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH1)) = N3.frac (134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G037082P07AtanDown ^ 2)) * q11EdgeS005G037082P07AtanH1)) = q11EdgeS005G037082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G037082P07AtanDown ^ 2) 0 5 q11EdgeS005G037082P07AtanH1 q11EdgeS005G037082P07AtanH0 q11EdgeS005G037082P07AtanH1_exact hBridge33
theorem q11EdgeS005G037082P07AtanP0_exact : (q11EdgeS005G037082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G037082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G037082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G037082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_07d835bcc6e6fc0b : q11EdgeS005G037082P07AtanP1 = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanP1_exact : (q11EdgeS005G037082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G037082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G037082P07AtanP1 = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_07d835bcc6e6fc0b
  have hBridge2 : q11EdgeS005G037082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G037082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge10 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (926713527191514168561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P07AtanP0 * (q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (926713527191514168561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (926713527191514168561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P07AtanP0 * (q11EdgeS005G037082P07AtanDown ^ 2)) = q11EdgeS005G037082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07AtanDown ^ 2) 0 q11EdgeS005G037082P07AtanP0 q11EdgeS005G037082P07AtanP1 q11EdgeS005G037082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57ec456bd256fb45 : q11EdgeS005G037082P07AtanP2 = N3.frac (858797961479737270271951326053611120810721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanP2_exact : (q11EdgeS005G037082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G037082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G037082P07AtanP2 = N3.frac (858797961479737270271951326053611120810721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57ec456bd256fb45
  have hBridge2 : q11EdgeS005G037082P07AtanP1 = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_07d835bcc6e6fc0b
  have hBridge3 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge10 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (926713527191514168561 : Int) * (926713527191514168561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (858797961479737270271951326053611120810721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P07AtanP1 * (q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (858797961479737270271951326053611120810721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (858797961479737270271951326053611120810721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (858797961479737270271951326053611120810721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P07AtanP1 * (q11EdgeS005G037082P07AtanDown ^ 2)) = q11EdgeS005G037082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07AtanDown ^ 2) 1 q11EdgeS005G037082P07AtanP1 q11EdgeS005G037082P07AtanP2 q11EdgeS005G037082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6e05ef7744a05abd : q11EdgeS005G037082P07AtanP3 = N3.frac (795859688027769442321745851104325453421145108436655556569942481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanP3_exact : (q11EdgeS005G037082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G037082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G037082P07AtanP3 = N3.frac (795859688027769442321745851104325453421145108436655556569942481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6e05ef7744a05abd
  have hBridge2 : q11EdgeS005G037082P07AtanP2 = N3.frac (858797961479737270271951326053611120810721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_57ec456bd256fb45
  have hBridge3 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge10 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (858797961479737270271951326053611120810721 : Int) * (926713527191514168561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (795859688027769442321745851104325453421145108436655556569942481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P07AtanP2 * (q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (795859688027769442321745851104325453421145108436655556569942481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (795859688027769442321745851104325453421145108436655556569942481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (795859688027769442321745851104325453421145108436655556569942481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P07AtanP2 * (q11EdgeS005G037082P07AtanDown ^ 2)) = q11EdgeS005G037082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07AtanDown ^ 2) 2 q11EdgeS005G037082P07AtanP2 q11EdgeS005G037082P07AtanP3 q11EdgeS005G037082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fdf803abc59aa384 : q11EdgeS005G037082P07AtanP4 = N3.frac (737533938641752300280663277100158088019979792700830465331857694206673722292308539841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanP4_exact : (q11EdgeS005G037082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G037082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G037082P07AtanP4 = N3.frac (737533938641752300280663277100158088019979792700830465331857694206673722292308539841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fdf803abc59aa384
  have hBridge2 : q11EdgeS005G037082P07AtanP3 = N3.frac (795859688027769442321745851104325453421145108436655556569942481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6e05ef7744a05abd
  have hBridge3 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge10 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (795859688027769442321745851104325453421145108436655556569942481 : Int) * (926713527191514168561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (737533938641752300280663277100158088019979792700830465331857694206673722292308539841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P07AtanP3 * (q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (737533938641752300280663277100158088019979792700830465331857694206673722292308539841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (737533938641752300280663277100158088019979792700830465331857694206673722292308539841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (737533938641752300280663277100158088019979792700830465331857694206673722292308539841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P07AtanP3 * (q11EdgeS005G037082P07AtanDown ^ 2)) = q11EdgeS005G037082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07AtanDown ^ 2) 3 q11EdgeS005G037082P07AtanP3 q11EdgeS005G037082P07AtanP4 q11EdgeS005G037082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_53c841c80bfd8b77 : q11EdgeS005G037082P07AtanP5 = N3.frac (683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanP5_exact : (q11EdgeS005G037082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G037082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G037082P07AtanP5 = N3.frac (683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_53c841c80bfd8b77
  have hBridge2 : q11EdgeS005G037082P07AtanP4 = N3.frac (737533938641752300280663277100158088019979792700830465331857694206673722292308539841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_fdf803abc59aa384
  have hBridge3 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge10 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (737533938641752300280663277100158088019979792700830465331857694206673722292308539841 : Int) * (926713527191514168561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P07AtanP4 * (q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P07AtanP4 * (q11EdgeS005G037082P07AtanDown ^ 2)) = q11EdgeS005G037082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07AtanDown ^ 2) 4 q11EdgeS005G037082P07AtanP4 q11EdgeS005G037082P07AtanP5 q11EdgeS005G037082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b9d43bd2c858bb53 : q11EdgeS005G037082P07AtanP6 = N3.frac (633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanP6_exact : (q11EdgeS005G037082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G037082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G037082P07AtanP6 = N3.frac (633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b9d43bd2c858bb53
  have hBridge2 : q11EdgeS005G037082P07AtanP5 = N3.frac (683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_53c841c80bfd8b77
  have hBridge3 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30441969831 : Int) * (30441969831 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (926713527191514168561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G037082P07AtanDown ^ 2) = (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanDown) := pow_two q11EdgeS005G037082P07AtanDown
  have hBridge10 : (q11EdgeS005G037082P07AtanDown ^ 2) = N3.frac (926713527191514168561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (683482677702148062697951336849226268466014247511321341111857752442603533375285476350491610219929058138801 : Int) * (926713527191514168561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G037082P07AtanP5 * (q11EdgeS005G037082P07AtanDown ^ 2)) = N3.frac (633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G037082P07AtanP5 * (q11EdgeS005G037082P07AtanDown ^ 2)) = q11EdgeS005G037082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G037082P07AtanDown ^ 2) 5 q11EdgeS005G037082P07AtanP5 q11EdgeS005G037082P07AtanP6 q11EdgeS005G037082P07AtanP5_exact hBridge19
def q11EdgeS005G037082P07AtanSeries : QI := ⟨((310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Rat) / (55 * 2 ^ 494)), ((310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Rat) / (55 * 2 ^ 494))⟩
def q11EdgeS005G037082P07AtanShifted : QI := ⟨((310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Rat) / (55 * 2 ^ 494)), ((310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Rat) / (55 * 2 ^ 494))⟩
def q11EdgeS005G037082P07AtanPositive : QI := ⟨((78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327 : Rat) / (1049041748046875 * 2 ^ 494)), ((78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889 : Rat) / (1049041748046875 * 2 ^ 494))⟩
def q11EdgeS005G037082P07AtanValue : QI := ⟨((-802917570435 : Rat) / 549755813888), ((-401458785217 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_0842635082a1035b : q11EdgeS005G037082P07AtanSeries.lo = N3.frac (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4306a3a3da7f4747 : q11EdgeS005G037082P07AtanSeries.hi = N3.frac (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanSeries_exact : atser q11EdgeS005G037082P07AtanRatio = q11EdgeS005G037082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G037082P07AtanRatio q11EdgeS005G037082P07AtanDown q11EdgeS005G037082P07AtanUp q11EdgeS005G037082P07AtanH0 q11EdgeS005G037082P07AtanP6 q11EdgeS005G037082P07AtanSeries
    q11EdgeS005G037082P07AtanDown_exact q11EdgeS005G037082P07AtanUp_exact q11EdgeS005G037082P07AtanH0_exact q11EdgeS005G037082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P07AtanDown = N3.frac (30441969831) (274877906944) := by simp only [q11EdgeS005G037082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082P07AtanUp = N3.frac (121767879325) (1099511627776) := by simp only [q11EdgeS005G037082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G037082P07AtanH0 = N3.frac (134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8ead2f8a512255a1
  have hBridge7 : q11EdgeS005G037082P07AtanP6 = N3.frac (633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b9d43bd2c858bb53
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 274877906944 ≤ (30441969831 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G037082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (30441969831 : Int) * (134894696245358779844961830103389732257955863282384600951741876965660286802329982190526945620228324355686010330593931 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (4106460273463120949811298889353937840231859899771912655911900105487944273831336778350788572563568233367476039792694783813695661 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanH0) = N3.frac (4106460273463120949811298889353937840231859899771912655911900105487944273831336778350788572563568233367476039792694783813695661) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30441969831 : Int) * (633392643027658503405008439277226591225906953164896863949850569365910890234020400989167780280102932512472134182983303648435361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (19281719730225332659225877682777727335450028773858920300587862529595232120338401576750768125084130201119305740026561563242381489915593991 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanP6) = N3.frac (19281719730225332659225877682777727335450028773858920300587862529595232120338401576750768125084130201119305740026561563242381489915593991) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (19281719730225332659225877682777727335450028773858920300587862529595232120338401576750768125084130201119305740026561563242381489915593991 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1483209210017333281478913667905979025803848367219916946199066348430402470795261659750059086544933092393792749232812427941721653070430307 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanP6) / (13 : Rat)) = N3.frac (1483209210017333281478913667905979025803848367219916946199066348430402470795261659750059086544933092393792749232812427941721653070430307) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((4106460273463120949811298889353937840231859899771912655911900105487944273831336778350788572563568233367476039792694783813695661 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (1483209210017333281478913667905979025803848367219916946199066348430402470795261659750059086544933092393792749232812427941721653070430307 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanH0) - ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanP6) / (13 : Rat))) = N3.frac (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((4106460273463120949811298889353937840231859899771912655911900105487944273831336778350788572563568233367476039792694783813695661 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (1483209210017333281478913667905979025803848367219916946199066348430402470795261659750059086544933092393792749232812427941721653070430307 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (310275365738288935843364593591963007530613853352823952140751244654403885910146116355180453097094815717146882329781754182963170713370402482308521235781 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanH0) + ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanP6) / (13 : Rat))) = N3.frac (310275365738288935843364593591963007530613853352823952140751244654403885910146116355180453097094815717146882329781754182963170713370402482308521235781) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((121767879325 : Int) * 274877906944 - (30441969831 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G037082P07AtanUp - q11EdgeS005G037082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((310275365738288935843364593591963007530613853352823952140751244654403885910146116355180453097094815717146882329781754182963170713370402482308521235781 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 494 : Nat) : Int)) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Int) * ((55 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanH0) + ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P07AtanUp - q11EdgeS005G037082P07AtanDown)) = N3.frac (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G037082P07AtanSeries.lo = N3.frac (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0842635082a1035b
  have hBridge52 : q11EdgeS005G037082P07AtanSeries.hi = N3.frac (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4306a3a3da7f4747
  have hInt53 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanH0) - ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanP6) / (13 : Rat))) = q11EdgeS005G037082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanH0) + ((q11EdgeS005G037082P07AtanDown * q11EdgeS005G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G037082P07AtanUp - q11EdgeS005G037082P07AtanDown)) = q11EdgeS005G037082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0e06f46b24edcf7a : q11EdgeS005G037082P07AtanShifted.lo = N3.frac (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00761b0b1e7b3779 : q11EdgeS005G037082P07AtanShifted.hi = N3.frac (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901) (((55 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanShifted_exact : atanS q11EdgeS005G037082P07AtanReduced = q11EdgeS005G037082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G037082P07AtanReduced q11EdgeS005G037082P07AtanRatio q11EdgeS005G037082P07AtanIndex q11EdgeS005G037082P07AtanSeries q11EdgeS005G037082P07AtanShifted
    q11EdgeS005G037082P07AtanIndex_exact q11EdgeS005G037082P07AtanRatio_exact q11EdgeS005G037082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P07AtanSeries.lo = N3.frac (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0842635082a1035b
  have hBridge5 : q11EdgeS005G037082P07AtanSeries.hi = N3.frac (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4306a3a3da7f4747
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 494 : Nat) : Int) + (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Int) * 1) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Int) * 1 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G037082P07AtanSeries.lo) = N3.frac (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 494 : Nat) : Int) + (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Int) * 1) * (((55 * 2 ^ 494 : Nat) : Int) : Int) = (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Int) * 1 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G037082P07AtanSeries.hi) = N3.frac (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901) (((55 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G037082P07AtanShifted.lo = N3.frac (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e06f46b24edcf7a
  have hBridge17 : q11EdgeS005G037082P07AtanShifted.hi = N3.frac (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00761b0b1e7b3779
  have hInt18 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G037082P07AtanSeries.lo) = q11EdgeS005G037082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Int) * ((55 * 2 ^ 494 : Nat) : Int) = (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Int) * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G037082P07AtanSeries.hi) = q11EdgeS005G037082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G037082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39176c7dafd0ce34 : q11EdgeS005G037082P07AtanPositive.lo = N3.frac (78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0011195b4e2dbc7c : q11EdgeS005G037082P07AtanPositive.hi = N3.frac (78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G037082P07AtanPositive_exact : atanP q11EdgeS005G037082P07AtanMagnitude = q11EdgeS005G037082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G037082P07AtanMagnitude q11EdgeS005G037082P07AtanReduced q11EdgeS005G037082P07AtanShifted q11EdgeS005G037082P07AtanPositive
    q11EdgeS005G037082P07AtanReduced_exact q11EdgeS005G037082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P07AtanMagnitude = N3.frac (131473182837208111997) (14560292276718750000) := by simp only [q11EdgeS005G037082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (14560292276718750000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 14560292276718750000 < (131473182837208111997 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G037082P07AtanShifted.lo = N3.frac (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e06f46b24edcf7a
  have hBridge24 : q11EdgeS005G037082P07AtanShifted.hi = N3.frac (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901) (((55 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00761b0b1e7b3779
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 494 : Nat) : Int) - (310275365740847408152885129846696627334379629313748769730370604226594731411261966649339613787203008215659330080555638259017227659696444280041244824901 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327 : Int) * 100000000000000000000 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P07AtanShifted.hi) = N3.frac (78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((55 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 494 : Nat) : Int) - (310275365738125782830262686931000327027144195659985528820357053790321988611818772083392974314522309217626939689618436980547561346296813100470773902011 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889 : Int) * 200000000000000000000 * ((55 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P07AtanShifted.lo) = N3.frac (78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G037082P07AtanPositive.lo = N3.frac (78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39176c7dafd0ce34
  have hBridge46 : q11EdgeS005G037082P07AtanPositive.hi = N3.frac (78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0011195b4e2dbc7c
  have hInt47 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G037082P07AtanShifted.hi) = q11EdgeS005G037082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G037082P07AtanShifted.lo) = q11EdgeS005G037082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G037082P07AtanValue_exact : atanI q11EdgeS005G037082P07AtanArgument = q11EdgeS005G037082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G037082P07AtanArgument q11EdgeS005G037082P07AtanMagnitude q11EdgeS005G037082P07AtanPositive q11EdgeS005G037082P07AtanValue
    q11EdgeS005G037082P07AtanMagnitude_exact q11EdgeS005G037082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P07AtanArgument = N3.frac (-131473182837208111997) (14560292276718750000) := by simp only [q11EdgeS005G037082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (14560292276718750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-131473182837208111997 : Int) * 1 < (0 : Int) * 14560292276718750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G037082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G037082P07AtanPositive.lo = N3.frac (78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_39176c7dafd0ce34
  have hBridge10 : q11EdgeS005G037082P07AtanPositive.hi = N3.frac (78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0011195b4e2dbc7c
  have hBridge11 : (-q11EdgeS005G037082P07AtanPositive.hi) = N3.frac (-78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt13 : (-1605835140870 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) ≤ (-78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42076726077099231477680569381296560855530873070035524951498752039685640486059056027471506200496539997537354433940065422651941734184146808675960670346487831394779136 rfl
  have hInt14 : (-78363127547624553759178066821377093968269610517435989434934499768864651249580657695727756269985399178365218295774323277684583926121705659721729007084541378689803889 : Int) * 1099511627776 < ((-1605835140870 : Int)+1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11578327131456884999190633005773485024523157507018666703893008203875436274905665568346254945907228256772170944709110908363570347803620595025901729653512168605220863 rfl
  have hBridge15 : (rdn (-q11EdgeS005G037082P07AtanPositive.hi)) = N3.frac (-1605835140870) 1099511627776 := root129_rdn_cert (-1605835140870 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G037082P07AtanPositive.lo) = N3.frac (-78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt18 : ((-1605835140868 : Int)-1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) < (-78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45498293049397903514929779004049106514574339306694754594442197179421859190614411727384511194950242034247039819923766456525756045964687195643015609168028109528629247 rfl
  have hInt19 : (-78363127547572642875528473598110491740010555224690030515081395478324642002434924584093793364500111798603590305644851103922693847877301041273696602716892275558013327 : Int) * 1099511627776 ≤ (-1605835140868 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8156760159158212961941423383020939365479691270359437060949563064139217570350309868433249951453526220062485558725409874489756036023080208058846790831971890471370752 rfl
  have hBridge20 : (rup (-q11EdgeS005G037082P07AtanPositive.lo)) = N3.frac (-1605835140868) 1099511627776 := root129_rup_cert (-1605835140868 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G037082P07AtanValue.lo = N3.frac (-802917570435) (549755813888) := by simp only [q11EdgeS005G037082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G037082P07AtanValue.hi = N3.frac (-401458785217) (274877906944) := by simp only [q11EdgeS005G037082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-1605835140870 : Int) * 549755813888 = (-802917570435 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G037082P07AtanPositive.hi)) = q11EdgeS005G037082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-1605835140868 : Int) * 274877906944 = (-401458785217 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G037082P07AtanPositive.lo)) = q11EdgeS005G037082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G037082P07 : EV := ⟨⟨((415108501947 : Rat) / 549755813888), ((415108501949 : Rat) / 549755813888)⟩, ⟨((8302374321 : Rat) / 34359738368), ((531351956547 : Rat) / 2199023255552)⟩, ⟨((-802917570435 : Rat) / 549755813888), ((-401458785217 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G037082P07AtU_exact : edge q11EdgeS005G037082P07U q11EdgeS005G037082Y = q11EdgeS005G037082P07 := by
  refine q11Edge082_exact q11EdgeS005G037082P07U q11EdgeS005G037082Y q11EdgeS005G037082P07LogArgument q11EdgeS005G037082P07AtanArgument q11EdgeS005G037082P07LogValue q11EdgeS005G037082P07AtanValue q11EdgeS005G037082P07
    q11EdgeS005G037082P07LogArgument_exact q11EdgeS005G037082P07AtanArgument_exact q11EdgeS005G037082P07LogValue_exact q11EdgeS005G037082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G037082P07U = N3.frac (-131473182837208111997) (103883198488243500625) := by simp only [q11EdgeS005G037082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G037082Y = N3.frac (23296467642750000) (166213117581189601) := by simp only [q11EdgeS005G037082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (103883198488243500625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-131473182837208111997 : Int) * 1 < (0 : Int) * 103883198488243500625 := by decide +kernel
  have hBridge19 : q11EdgeS005G037082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (166213117581189601 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 166213117581189601 ≤ (23296467642750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G037082P07LogValue.lo = N3.frac (8302374321) (17179869184) := by simp only [q11EdgeS005G037082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G037082P07LogValue.hi = N3.frac (531351956547) (1099511627776) := by simp only [q11EdgeS005G037082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (8302374321 : Int) * (34359738368 : Int) = (8302374321 : Int) * 2 * 17179869184 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.lo) = N3.frac (8302374321) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (531351956547 : Int) * (2199023255552 : Int) = (531351956547 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.hi) = N3.frac (531351956547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G037082P07AtanValue.lo = N3.frac (-802917570435) (549755813888) := by simp only [q11EdgeS005G037082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G037082P07AtanValue.hi = N3.frac (-401458785217) (274877906944) := by simp only [q11EdgeS005G037082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((531351956547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1667671299005 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1667671299005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (103883198488243500625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (45688313867354365508498489344000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-131473182837208111997 : Int) * (-1667671299005 : Int) * (45688313867354365508498489344000 : Int) = (43850810721289744716312102932597 : Int) * 103883198488243500625 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.hi) - (1 : Rat))) = N3.frac (43850810721289744716312102932597) (45688313867354365508498489344000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (23296467642750000 : Int) * (-802917570435 : Int) * (5711039233419295688562311168 : Int) = (-1169071449964651346381015625 : Int) * 166213117581189601 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G037082Y * q11EdgeS005G037082P07AtanValue.lo) = N3.frac (-1169071449964651346381015625) (5711039233419295688562311168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (45688313867354365508498489344000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (5711039233419295688562311168 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (45688313867354365508498489344000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((43850810721289744716312102932597 : Int) * 5711039233419295688562311168 + (-1169071449964651346381015625 : Int) * 45688313867354365508498489344000) * (45688313867354365508498489344000 : Int) = (34498239121572533945263977932597 : Int) * 45688313867354365508498489344000 * 5711039233419295688562311168 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P07AtanValue.lo)) = N3.frac (34498239121572533945263977932597) (45688313867354365508498489344000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((8302374321 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-26057364047 : Int) * 34359738368 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.lo) - (1 : Rat)) = N3.frac (-26057364047) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (103883198488243500625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (274569193914389215796264960000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-131473182837208111997 : Int) * (-26057364047 : Int) * (274569193914389215796264960000 : Int) = (263526506738994162415952090143 : Int) * 103883198488243500625 * 34359738368 := by decide +kernel
  have hBridge67 : (q11EdgeS005G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.lo) - (1 : Rat))) = N3.frac (263526506738994162415952090143) (274569193914389215796264960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (166213117581189601 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2855519616709647844281155584 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (23296467642750000 : Int) * (-401458785217 : Int) * (2855519616709647844281155584 : Int) = (-584535724981597658576671875 : Int) * 166213117581189601 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G037082Y * q11EdgeS005G037082P07AtanValue.hi) = N3.frac (-584535724981597658576671875) (2855519616709647844281155584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274569193914389215796264960000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2855519616709647844281155584 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3569399520887059805351444480000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((263526506738994162415952090143 : Int) * 2855519616709647844281155584 + (-584535724981597658576671875 : Int) * 274569193914389215796264960000) * (3569399520887059805351444480000 : Int) = (2695174931379927038186537328109 : Int) * 274569193914389215796264960000 * 2855519616709647844281155584 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P07AtanValue.hi)) = N3.frac (2695174931379927038186537328109) (3569399520887059805351444480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (45688313867354365508498489344000 : Nat) := by decide +kernel
  have hInt79 : (830217003894 : Int) * 45688313867354365508498489344000 ≤ (34498239121572533945263977932597 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (34498239121572533945263977932597 : Int) * 1099511627776 < ((830217003894 : Int)+1) * 45688313867354365508498489344000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P07AtanValue.lo))) = N3.frac (830217003894) 1099511627776 := root129_rdn_cert (830217003894 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3569399520887059805351444480000 : Nat) := by decide +kernel
  have hInt83 : ((830217003898 : Int)-1) * 3569399520887059805351444480000 < (2695174931379927038186537328109 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (2695174931379927038186537328109 : Int) * 1099511627776 ≤ (830217003898 : Int) * 3569399520887059805351444480000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P07AtanValue.hi))) = N3.frac (830217003898) 1099511627776 := root129_rup_cert (830217003898 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G037082P07.g.lo = N3.frac (415108501947) (549755813888) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (830217003894 : Int) * 549755813888 = (415108501947 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P07AtanValue.lo))) = q11EdgeS005G037082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G037082P07.g.hi = N3.frac (415108501949) (549755813888) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (830217003898 : Int) * 549755813888 = (415108501949 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G037082Y * q11EdgeS005G037082P07AtanValue.hi))) = q11EdgeS005G037082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G037082P07.l.lo = N3.frac (8302374321) (34359738368) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (8302374321 : Int) * 34359738368 = (8302374321 : Int) * 34359738368 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.lo) = q11EdgeS005G037082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G037082P07.l.hi = N3.frac (531351956547) (2199023255552) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (531351956547 : Int) * 2199023255552 = (531351956547 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G037082P07LogValue.hi) = q11EdgeS005G037082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G037082P07.a.lo = N3.frac (-802917570435) (549755813888) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-802917570435 : Int) * 549755813888 = (-802917570435 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G037082P07AtanValue.lo = q11EdgeS005G037082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G037082P07.a.hi = N3.frac (-401458785217) (274877906944) := by simp only [q11EdgeS005G037082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-401458785217 : Int) * 274877906944 = (-401458785217 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G037082P07AtanValue.hi = q11EdgeS005G037082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G037082P07_exact : edge (q11EdgeS005G037082X - pinnedEdge 7) q11EdgeS005G037082Y = q11EdgeS005G037082P07 := by
  rw [q11EdgeS005G037082P07U_exact]
  exact q11EdgeS005G037082P07AtU_exact

end Li2Lean.P0.Q11Data
end
