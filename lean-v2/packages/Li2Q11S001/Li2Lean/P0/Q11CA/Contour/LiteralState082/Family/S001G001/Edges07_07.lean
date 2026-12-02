/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
import Li2Lean.P0.Q11CA.Contour.LiteralFacts
import Li2Lean.P0.Q11CA.Contour.LiteralGeneric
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
def q11EdgeS001G001082P07U : Rat := ((32002678779297462923 : Rat) / 25025346001178275625)
def q11EdgeS001G001082P07LogArgument : Rat := ((1027494373170371031714513806224559703929 : Rat) / 626267942478689510399370833448469140625)
def q11EdgeS001G001082P07AtanArgument : Rat := ((744248343704592161 : Rat) / 42392766250000000)
theorem q11EdgeS001G001082P07U_exact : q11EdgeS001G001082X - pinnedEdge 7 = q11EdgeS001G001082P07U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25025346001178275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (36 : Int) * 200202768009426205000) * (25025346001178275625 : Int) = (32002678779297462923 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 7) = N3.frac (32002678779297462923) (25025346001178275625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P07U = N3.frac (32002678779297462923) (25025346001178275625) := rfl
  have hInt9 : (25025346001178275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25025346001178275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32002678779297462923 : Int) * 25025346001178275625 = (32002678779297462923 : Int) * 25025346001178275625 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 7) = q11EdgeS001G001082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P07LogArgument_exact : q11EdgeS001G001082P07U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P07LogArgument := by
  have hBridge1 : q11EdgeS001G001082P07U = N3.frac (32002678779297462923) (25025346001178275625) := rfl
  have hInt2 : (25025346001178275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25025346001178275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (626267942478689510399370833448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32002678779297462923 : Int) * (32002678779297462923 : Int) * (626267942478689510399370833448469140625 : Int) = (1024171449050896151587951306224559703929 : Int) * 25025346001178275625 * 25025346001178275625 := rfl
  have hBridge6 : (q11EdgeS001G001082P07U * q11EdgeS001G001082P07U) = N3.frac (1024171449050896151587951306224559703929) (626267942478689510399370833448469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07U ^ 2) = (q11EdgeS001G001082P07U * q11EdgeS001G001082P07U) := pow_two q11EdgeS001G001082P07U
  have hBridge8 : (q11EdgeS001G001082P07U ^ 2) = N3.frac (1024171449050896151587951306224559703929) (626267942478689510399370833448469140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (626267942478689510399370833448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (626267942478689510399370833448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1024171449050896151587951306224559703929 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 626267942478689510399370833448469140625) * (626267942478689510399370833448469140625 : Int) = (1027494373170371031714513806224559703929 : Int) * 626267942478689510399370833448469140625 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P07U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (1027494373170371031714513806224559703929) (626267942478689510399370833448469140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P07LogArgument = N3.frac (1027494373170371031714513806224559703929) (626267942478689510399370833448469140625) := rfl
  have hInt23 : (626267942478689510399370833448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (626267942478689510399370833448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1027494373170371031714513806224559703929 : Int) * 626267942478689510399370833448469140625 = (1027494373170371031714513806224559703929 : Int) * 626267942478689510399370833448469140625 := rfl
  have hBridge26 : ((q11EdgeS001G001082P07U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P07AtanArgument_exact : q11EdgeS001G001082P07U / q11EdgeS001G001082Y = q11EdgeS001G001082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P07U = N3.frac (32002678779297462923) (25025346001178275625) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (25025346001178275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (42392766250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32002678779297462923 : Int) * 40040553601885241 * (42392766250000000 : Int) = (744248343704592161 : Int) * 25025346001178275625 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P07U / q11EdgeS001G001082Y) = N3.frac (744248343704592161) (42392766250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P07AtanArgument = N3.frac (744248343704592161) (42392766250000000) := rfl
  have hInt10 : (42392766250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (42392766250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (744248343704592161 : Int) * 42392766250000000 = (744248343704592161 : Int) * 42392766250000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P07U / q11EdgeS001G001082Y) = q11EdgeS001G001082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P07LogK : Int := 1
def q11EdgeS001G001082P07LogDown : Rat := ((901963787499 : Rat) / 1099511627776)
def q11EdgeS001G001082P07LogUp : Rat := ((225490946875 : Rat) / 274877906944)
def q11EdgeS001G001082P07LogY : Rat := ((-197547840277 : Rat) / 2001475415275)
theorem q11EdgeS001G001082P07LogK_exact : logRed q11EdgeS001G001082P07LogArgument = q11EdgeS001G001082P07LogK := by
  have hBridge1 : q11EdgeS001G001082P07LogArgument = N3.frac (1027494373170371031714513806224559703929) (626267942478689510399370833448469140625) := rfl
  have hInt2 : (626267942478689510399370833448469140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-292163121879902000874113304889521712706 : Int) * 1027494373170371031714513806224559703929 + (479341098941374623685690200841067353475 : Int) * 626267942478689510399370833448469140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P07LogArgument.num = (1027494373170371031714513806224559703929 : Int) ∧ q11EdgeS001G001082P07LogArgument.den = (626267942478689510399370833448469140625 : Nat) := N3.canonical hInt2 (-292163121879902000874113304889521712706) (479341098941374623685690200841067353475) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1027494373170371031714513806224559703929 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1027494373170371031714513806224559703929 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1027494373170371031714513806224559703929 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 626267942478689510399370833448469140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (626267942478689510399370833448469140625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 626267942478689510399370833448469140625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (626267942478689510399370833448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1252535884957379020798741666896938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1027494373170371031714513806224559703929 : Int) * 1 * (1252535884957379020798741666896938281250 : Int) = (1027494373170371031714513806224559703929 : Int) * 626267942478689510399370833448469140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P07LogArgument / pow2z (1 : Int)) = N3.frac (1027494373170371031714513806224559703929) (1252535884957379020798741666896938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (1252535884957379020798741666896938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252535884957379020798741666896938281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1027494373170371031714513806224559703929 : Int) * 3 ≤ (4 : Int) * 1252535884957379020798741666896938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1927660420318402988051425248914074013213 rfl
  have hBridge42 : (q11EdgeS001G001082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1252535884957379020798741666896938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1252535884957379020798741666896938281249 rfl
  have hInt45 : (2 : Int) * 1252535884957379020798741666896938281250 ≤ (1027494373170371031714513806224559703929 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577411349596355053546058084879802549287 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G001082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1027494373170371031714513806224559703929 : Int) - (Nat.log2 626267942478689510399370833448469140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G001082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G001082P07LogDown_exact : rdn (q11EdgeS001G001082P07LogArgument / pow2z q11EdgeS001G001082P07LogK) = q11EdgeS001G001082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogArgument = N3.frac (1027494373170371031714513806224559703929) (626267942478689510399370833448469140625) := rfl
  have hInt10 : (626267942478689510399370833448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1252535884957379020798741666896938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1027494373170371031714513806224559703929 : Int) * 1 * (1252535884957379020798741666896938281250 : Int) = (1027494373170371031714513806224559703929 : Int) * 626267942478689510399370833448469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P07LogArgument / pow2z q11EdgeS001G001082P07LogK) = N3.frac (1027494373170371031714513806224559703929) (1252535884957379020798741666896938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1252535884957379020798741666896938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901963787499 : Int) * 1252535884957379020798741666896938281250 ≤ (1027494373170371031714513806224559703929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666113066584665118763998412778116638154 rfl
  have hInt18 : (1027494373170371031714513806224559703929 : Int) * 1099511627776 < ((901963787499 : Int)+1) * 1252535884957379020798741666896938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 586422818372713902034743254118821643095 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P07LogArgument / pow2z q11EdgeS001G001082P07LogK)) = N3.frac (901963787499) 1099511627776 := root129_rdn_cert (901963787499 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P07LogDown = N3.frac (901963787499) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901963787499 : Int) * 1099511627776 = (901963787499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P07LogArgument / pow2z q11EdgeS001G001082P07LogK)) = q11EdgeS001G001082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P07LogUp_exact : rup (q11EdgeS001G001082P07LogArgument / pow2z q11EdgeS001G001082P07LogK) = q11EdgeS001G001082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G001082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogArgument = N3.frac (1027494373170371031714513806224559703929) (626267942478689510399370833448469140625) := rfl
  have hInt10 : (626267942478689510399370833448469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1252535884957379020798741666896938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1027494373170371031714513806224559703929 : Int) * 1 * (1252535884957379020798741666896938281250 : Int) = (1027494373170371031714513806224559703929 : Int) * 626267942478689510399370833448469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P07LogArgument / pow2z q11EdgeS001G001082P07LogK) = N3.frac (1027494373170371031714513806224559703929) (1252535884957379020798741666896938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1252535884957379020798741666896938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901963787500 : Int)-1) * 1252535884957379020798741666896938281250 < (1027494373170371031714513806224559703929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666113066584665118763998412778116638153 rfl
  have hInt18 : (1027494373170371031714513806224559703929 : Int) * 1099511627776 ≤ (901963787500 : Int) * 1252535884957379020798741666896938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 586422818372713902034743254118821643096 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P07LogArgument / pow2z q11EdgeS001G001082P07LogK)) = N3.frac (901963787500) 1099511627776 := root129_rup_cert (901963787500 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P07LogUp = N3.frac (225490946875) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901963787500 : Int) * 274877906944 = (225490946875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P07LogArgument / pow2z q11EdgeS001G001082P07LogK)) = q11EdgeS001G001082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P07LogY_exact : logCoordinate q11EdgeS001G001082P07LogDown = q11EdgeS001G001082P07LogY := by
  have hBridge1 : q11EdgeS001G001082P07LogDown = N3.frac (901963787499) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901963787499 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197547840277 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P07LogDown - (1 : Rat)) = N3.frac (-197547840277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901963787499 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001475415275 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P07LogDown + (1 : Rat)) = N3.frac (2001475415275) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197547840277 : Int) * 1099511627776 * (2001475415275 : Int) = (-197547840277 : Int) * 1099511627776 * (2001475415275 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P07LogDown - (1 : Rat)) / (q11EdgeS001G001082P07LogDown + (1 : Rat))) = N3.frac (-197547840277) (2001475415275) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P07LogDown = ((q11EdgeS001G001082P07LogDown - (1 : Rat)) / (q11EdgeS001G001082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P07LogDown = N3.frac (-197547840277) (2001475415275) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt23 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197547840277 : Int) * 2001475415275 = (-197547840277 : Int) * 2001475415275 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P07LogDown = q11EdgeS001G001082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P07LogH0 : Rat := ((102459933264036741240063254932997239952112626564672209903637447136416364069368991049358741692143638579357901009810944413203716 : Rat) / 102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875)
def q11EdgeS001G001082P07LogH1 : Rat := ((8548006398599305628079631039033229092566415491993837316970791662972014994706545715313063840053287329 : Rat) / 25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875)
def q11EdgeS001G001082P07LogH2 : Rat := ((1281743858335856694833817241308020866553420352389952455374458583249154655776 : Rat) / 6364096466411156924283323140408861804632713731084140341230922672104248046875)
def q11EdgeS001G001082P07LogH3 : Rat := ((228687531937948153198114674622809598433711429864969 : Rat) / 1588679290331536812383761952891436008910293382421875)
def q11EdgeS001G001082P07LogH4 : Rat := ((44416168560235534667512436 : Rat) / 396584479957073136629236875)
def q11EdgeS001G001082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P07LogP1 : Rat := ((39025149198107103436729 : Rat) / 4005903837950233703325625)
def q11EdgeS001G001082P07LogP2 : Rat := ((1522962269934519498399947027332843162906219441 : Rat) / 16047265558904412246300625786782181908184781640625)
def q11EdgeS001G001082P07LogP3 : Rat := ((59433829807282487608616641045030683981128327768475164831659733248489 : Rat) / 64283802691021787113972961014230927319522360920041821628595178506103515625)
def q11EdgeS001G001082P07LogP4 : Rat := ((2319414075644104233289177081342952277780904555850626080196344097568519947237858559246352481 : Rat) / 257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625)
def q11EdgeS001G001082P07LogP5 : Rat := ((90515480354200842871872634215722863279285832423101980124994176918913506388947560847521392410836153048872815674649 : Rat) / 1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625)
def q11EdgeS001G001082P07LogP6 : Rat := ((3532380125561020298155295540405750538226355387423412343956362242828039464225133065167657849677717169733172188121585961339879848620783121 : Rat) / 4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625)
theorem q11EdgeS001G001082P07LogH6_exact : hsum (q11EdgeS001G001082P07LogY ^ 2) 6 0 = q11EdgeS001G001082P07LogH6 := by
  have hBridge1 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt2 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge6 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge8 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P07LogH5_exact : hsum (q11EdgeS001G001082P07LogY ^ 2) 5 1 = q11EdgeS001G001082P07LogH5 := by
  have hBridge1 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt2 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge6 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge8 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39025149198107103436729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4005903837950233703325625 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH6)) = q11EdgeS001G001082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 5 0 q11EdgeS001G001082P07LogH6 q11EdgeS001G001082P07LogH5 q11EdgeS001G001082P07LogH6_exact hBridge32
theorem q11EdgeS001G001082P07LogH4_exact : hsum (q11EdgeS001G001082P07LogY ^ 2) 4 2 = q11EdgeS001G001082P07LogH4 := by
  have hBridge1 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt2 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge6 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge8 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogH4 = N3.frac (44416168560235534667512436) (396584479957073136629236875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44064942217452570736581875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39025149198107103436729 : Int) * (1 : Int) * (44064942217452570736581875 : Int) = (39025149198107103436729 : Int) * 4005903837950233703325625 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH5) = N3.frac (39025149198107103436729) (44064942217452570736581875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44064942217452570736581875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396584479957073136629236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44064942217452570736581875 + (39025149198107103436729 : Int) * 9) * (396584479957073136629236875 : Int) = (44416168560235534667512436 : Int) * 9 * 44064942217452570736581875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH5)) = N3.frac (44416168560235534667512436) (396584479957073136629236875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396584479957073136629236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396584479957073136629236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44416168560235534667512436 : Int) * 396584479957073136629236875 = (44416168560235534667512436 : Int) * 396584479957073136629236875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH5)) = q11EdgeS001G001082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 4 1 q11EdgeS001G001082P07LogH5 q11EdgeS001G001082P07LogH4 q11EdgeS001G001082P07LogH5_exact hBridge32
theorem q11EdgeS001G001082P07LogH3_exact : hsum (q11EdgeS001G001082P07LogY ^ 2) 3 3 = q11EdgeS001G001082P07LogH3 := by
  have hBridge1 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt2 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge6 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge8 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogH3 = N3.frac (228687531937948153198114674622809598433711429864969) (1588679290331536812383761952891436008910293382421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P07LogH4 = N3.frac (44416168560235534667512436) (396584479957073136629236875) := rfl
  have hInt19 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396584479957073136629236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1588679290331536812383761952891436008910293382421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39025149198107103436729 : Int) * (44416168560235534667512436 : Int) * (1588679290331536812383761952891436008910293382421875 : Int) = (1733347604871465714720109924033025732240946661844 : Int) * 4005903837950233703325625 * 396584479957073136629236875 := rfl
  have hBridge23 : ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH4) = N3.frac (1733347604871465714720109924033025732240946661844) (1588679290331536812383761952891436008910293382421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1588679290331536812383761952891436008910293382421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1588679290331536812383761952891436008910293382421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1588679290331536812383761952891436008910293382421875 + (1733347604871465714720109924033025732240946661844 : Int) * 7) * (1588679290331536812383761952891436008910293382421875 : Int) = (228687531937948153198114674622809598433711429864969 : Int) * 7 * 1588679290331536812383761952891436008910293382421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH4)) = N3.frac (228687531937948153198114674622809598433711429864969) (1588679290331536812383761952891436008910293382421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1588679290331536812383761952891436008910293382421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1588679290331536812383761952891436008910293382421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228687531937948153198114674622809598433711429864969 : Int) * 1588679290331536812383761952891436008910293382421875 = (228687531937948153198114674622809598433711429864969 : Int) * 1588679290331536812383761952891436008910293382421875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH4)) = q11EdgeS001G001082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 3 2 q11EdgeS001G001082P07LogH4 q11EdgeS001G001082P07LogH3 q11EdgeS001G001082P07LogH4_exact hBridge32
theorem q11EdgeS001G001082P07LogH2_exact : hsum (q11EdgeS001G001082P07LogY ^ 2) 2 4 = q11EdgeS001G001082P07LogH2 := by
  have hBridge1 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt2 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge6 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge8 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogH2 = N3.frac (1281743858335856694833817241308020866553420352389952455374458583249154655776) (6364096466411156924283323140408861804632713731084140341230922672104248046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P07LogH3 = N3.frac (228687531937948153198114674622809598433711429864969) (1588679290331536812383761952891436008910293382421875) := rfl
  have hInt19 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1588679290331536812383761952891436008910293382421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6364096466411156924283323140408861804632713731084140341230922672104248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39025149198107103436729 : Int) * (228687531937948153198114674622809598433711429864969 : Int) * (6364096466411156924283323140408861804632713731084140341230922672104248046875 : Int) = (8924565053625309977152613226248505626877606173124387128274048828305046401 : Int) * 4005903837950233703325625 * 1588679290331536812383761952891436008910293382421875 := rfl
  have hBridge23 : ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH3) = N3.frac (8924565053625309977152613226248505626877606173124387128274048828305046401) (6364096466411156924283323140408861804632713731084140341230922672104248046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6364096466411156924283323140408861804632713731084140341230922672104248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6364096466411156924283323140408861804632713731084140341230922672104248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6364096466411156924283323140408861804632713731084140341230922672104248046875 + (8924565053625309977152613226248505626877606173124387128274048828305046401 : Int) * 5) * (6364096466411156924283323140408861804632713731084140341230922672104248046875 : Int) = (1281743858335856694833817241308020866553420352389952455374458583249154655776 : Int) * 5 * 6364096466411156924283323140408861804632713731084140341230922672104248046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH3)) = N3.frac (1281743858335856694833817241308020866553420352389952455374458583249154655776) (6364096466411156924283323140408861804632713731084140341230922672104248046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6364096466411156924283323140408861804632713731084140341230922672104248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6364096466411156924283323140408861804632713731084140341230922672104248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1281743858335856694833817241308020866553420352389952455374458583249154655776 : Int) * 6364096466411156924283323140408861804632713731084140341230922672104248046875 = (1281743858335856694833817241308020866553420352389952455374458583249154655776 : Int) * 6364096466411156924283323140408861804632713731084140341230922672104248046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH3)) = q11EdgeS001G001082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 2 3 q11EdgeS001G001082P07LogH3 q11EdgeS001G001082P07LogH2 q11EdgeS001G001082P07LogH3_exact hBridge32
theorem q11EdgeS001G001082P07LogH1_exact : hsum (q11EdgeS001G001082P07LogY ^ 2) 1 5 = q11EdgeS001G001082P07LogH1 := by
  have hBridge1 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt2 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge6 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge8 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogH1 = N3.frac (8548006398599305628079631039033229092566415491993837316970791662972014994706545715313063840053287329) (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P07LogH2 = N3.frac (1281743858335856694833817241308020866553420352389952455374458583249154655776) (6364096466411156924283323140408861804632713731084140341230922672104248046875) := rfl
  have hInt19 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6364096466411156924283323140408861804632713731084140341230922672104248046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39025149198107103436729 : Int) * (1281743858335856694833817241308020866553420352389952455374458583249154655776 : Int) * (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 : Int) = (50020245305314262681270932424657427797418460227308746456125421326509480569908389282565640590396704 : Int) * 4005903837950233703325625 * 6364096466411156924283323140408861804632713731084140341230922672104248046875 := rfl
  have hBridge23 : ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH2) = N3.frac (50020245305314262681270932424657427797418460227308746456125421326509480569908389282565640590396704) (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 + (50020245305314262681270932424657427797418460227308746456125421326509480569908389282565640590396704 : Int) * 3) * (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 : Int) = (8548006398599305628079631039033229092566415491993837316970791662972014994706545715313063840053287329 : Int) * 3 * 25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH2)) = N3.frac (8548006398599305628079631039033229092566415491993837316970791662972014994706545715313063840053287329) (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8548006398599305628079631039033229092566415491993837316970791662972014994706545715313063840053287329 : Int) * 25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 = (8548006398599305628079631039033229092566415491993837316970791662972014994706545715313063840053287329 : Int) * 25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH2)) = q11EdgeS001G001082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 1 4 q11EdgeS001G001082P07LogH2 q11EdgeS001G001082P07LogH1 q11EdgeS001G001082P07LogH2_exact hBridge32
theorem q11EdgeS001G001082P07LogH0_exact : hsum (q11EdgeS001G001082P07LogY ^ 2) 0 6 = q11EdgeS001G001082P07LogH0 := by
  have hBridge1 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt2 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge6 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge8 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P07LogH0 = N3.frac (102459933264036741240063254932997239952112626564672209903637447136416364069368991049358741692143638579357901009810944413203716) (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P07LogH1 = N3.frac (8548006398599305628079631039033229092566415491993837316970791662972014994706545715313063840053287329) (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875) := rfl
  have hInt19 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39025149198107103436729 : Int) * (8548006398599305628079631039033229092566415491993837316970791662972014994706545715313063840053287329 : Int) * (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 : Int) = (333587225051712081217480167407623887385881277280562324957202249416793517569932290667383141425520525064008197177430008906841 : Int) * 4005903837950233703325625 * 25493958459881974096195080319825714994306991095299585711543998724936516542409911978091494598388671875 := rfl
  have hBridge23 : ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH1) = N3.frac (333587225051712081217480167407623887385881277280562324957202249416793517569932290667383141425520525064008197177430008906841) (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 + (333587225051712081217480167407623887385881277280562324957202249416793517569932290667383141425520525064008197177430008906841 : Int) * 1) * (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 : Int) = (102459933264036741240063254932997239952112626564672209903637447136416364069368991049358741692143638579357901009810944413203716 : Int) * 1 * 102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH1)) = N3.frac (102459933264036741240063254932997239952112626564672209903637447136416364069368991049358741692143638579357901009810944413203716) (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102459933264036741240063254932997239952112626564672209903637447136416364069368991049358741692143638579357901009810944413203716 : Int) * 102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 = (102459933264036741240063254932997239952112626564672209903637447136416364069368991049358741692143638579357901009810944413203716 : Int) * 102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P07LogY ^ 2) * q11EdgeS001G001082P07LogH1)) = q11EdgeS001G001082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 0 5 q11EdgeS001G001082P07LogH1 q11EdgeS001G001082P07LogH0 q11EdgeS001G001082P07LogH1_exact hBridge32
theorem q11EdgeS001G001082P07LogP0_exact : (q11EdgeS001G001082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P07LogP0 := by
  have hBridge1 : q11EdgeS001G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P07LogP1_exact : (q11EdgeS001G001082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P07LogP1 := by
  have hBridge1 : q11EdgeS001G001082P07LogP1 = N3.frac (39025149198107103436729) (4005903837950233703325625) := rfl
  have hBridge2 : q11EdgeS001G001082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt4 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge8 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge10 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39025149198107103436729 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 1 * 4005903837950233703325625 := rfl
  have hBridge15 : (q11EdgeS001G001082P07LogP0 * (q11EdgeS001G001082P07LogY ^ 2)) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39025149198107103436729 : Int) * 4005903837950233703325625 = (39025149198107103436729 : Int) * 4005903837950233703325625 := rfl
  have hBridge19 : (q11EdgeS001G001082P07LogP0 * (q11EdgeS001G001082P07LogY ^ 2)) = q11EdgeS001G001082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 0 q11EdgeS001G001082P07LogP0 q11EdgeS001G001082P07LogP1 q11EdgeS001G001082P07LogP0_exact hBridge19
theorem q11EdgeS001G001082P07LogP2_exact : (q11EdgeS001G001082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P07LogP2 := by
  have hBridge1 : q11EdgeS001G001082P07LogP2 = N3.frac (1522962269934519498399947027332843162906219441) (16047265558904412246300625786782181908184781640625) := rfl
  have hBridge2 : q11EdgeS001G001082P07LogP1 = N3.frac (39025149198107103436729) (4005903837950233703325625) := rfl
  have hBridge3 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt4 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge8 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge10 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge9.trans hBridge8
  have hInt11 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16047265558904412246300625786782181908184781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39025149198107103436729 : Int) * (39025149198107103436729 : Int) * (16047265558904412246300625786782181908184781640625 : Int) = (1522962269934519498399947027332843162906219441 : Int) * 4005903837950233703325625 * 4005903837950233703325625 := rfl
  have hBridge15 : (q11EdgeS001G001082P07LogP1 * (q11EdgeS001G001082P07LogY ^ 2)) = N3.frac (1522962269934519498399947027332843162906219441) (16047265558904412246300625786782181908184781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16047265558904412246300625786782181908184781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16047265558904412246300625786782181908184781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1522962269934519498399947027332843162906219441 : Int) * 16047265558904412246300625786782181908184781640625 = (1522962269934519498399947027332843162906219441 : Int) * 16047265558904412246300625786782181908184781640625 := rfl
  have hBridge19 : (q11EdgeS001G001082P07LogP1 * (q11EdgeS001G001082P07LogY ^ 2)) = q11EdgeS001G001082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 1 q11EdgeS001G001082P07LogP1 q11EdgeS001G001082P07LogP2 q11EdgeS001G001082P07LogP1_exact hBridge19
theorem q11EdgeS001G001082P07LogP3_exact : (q11EdgeS001G001082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P07LogP3 := by
  have hBridge1 : q11EdgeS001G001082P07LogP3 = N3.frac (59433829807282487608616641045030683981128327768475164831659733248489) (64283802691021787113972961014230927319522360920041821628595178506103515625) := rfl
  have hBridge2 : q11EdgeS001G001082P07LogP2 = N3.frac (1522962269934519498399947027332843162906219441) (16047265558904412246300625786782181908184781640625) := rfl
  have hBridge3 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt4 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge8 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge10 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge9.trans hBridge8
  have hInt11 : (16047265558904412246300625786782181908184781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64283802691021787113972961014230927319522360920041821628595178506103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1522962269934519498399947027332843162906219441 : Int) * (39025149198107103436729 : Int) * (64283802691021787113972961014230927319522360920041821628595178506103515625 : Int) = (59433829807282487608616641045030683981128327768475164831659733248489 : Int) * 16047265558904412246300625786782181908184781640625 * 4005903837950233703325625 := rfl
  have hBridge15 : (q11EdgeS001G001082P07LogP2 * (q11EdgeS001G001082P07LogY ^ 2)) = N3.frac (59433829807282487608616641045030683981128327768475164831659733248489) (64283802691021787113972961014230927319522360920041821628595178506103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64283802691021787113972961014230927319522360920041821628595178506103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64283802691021787113972961014230927319522360920041821628595178506103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59433829807282487608616641045030683981128327768475164831659733248489 : Int) * 64283802691021787113972961014230927319522360920041821628595178506103515625 = (59433829807282487608616641045030683981128327768475164831659733248489 : Int) * 64283802691021787113972961014230927319522360920041821628595178506103515625 := rfl
  have hBridge19 : (q11EdgeS001G001082P07LogP2 * (q11EdgeS001G001082P07LogY ^ 2)) = q11EdgeS001G001082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 2 q11EdgeS001G001082P07LogP2 q11EdgeS001G001082P07LogP3 q11EdgeS001G001082P07LogP2_exact hBridge19
theorem q11EdgeS001G001082P07LogP4_exact : (q11EdgeS001G001082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P07LogP4 := by
  have hBridge1 : q11EdgeS001G001082P07LogP4 = N3.frac (2319414075644104233289177081342952277780904555850626080196344097568519947237858559246352481) (257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625) := rfl
  have hBridge2 : q11EdgeS001G001082P07LogP3 = N3.frac (59433829807282487608616641045030683981128327768475164831659733248489) (64283802691021787113972961014230927319522360920041821628595178506103515625) := rfl
  have hBridge3 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt4 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge8 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge10 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge9.trans hBridge8
  have hInt11 : (64283802691021787113972961014230927319522360920041821628595178506103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59433829807282487608616641045030683981128327768475164831659733248489 : Int) * (39025149198107103436729 : Int) * (257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625 : Int) = (2319414075644104233289177081342952277780904555850626080196344097568519947237858559246352481 : Int) * 64283802691021787113972961014230927319522360920041821628595178506103515625 * 4005903837950233703325625 := rfl
  have hBridge15 : (q11EdgeS001G001082P07LogP3 * (q11EdgeS001G001082P07LogY ^ 2)) = N3.frac (2319414075644104233289177081342952277780904555850626080196344097568519947237858559246352481) (257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2319414075644104233289177081342952277780904555850626080196344097568519947237858559246352481 : Int) * 257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625 = (2319414075644104233289177081342952277780904555850626080196344097568519947237858559246352481 : Int) * 257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625 := rfl
  have hBridge19 : (q11EdgeS001G001082P07LogP3 * (q11EdgeS001G001082P07LogY ^ 2)) = q11EdgeS001G001082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 3 q11EdgeS001G001082P07LogP3 q11EdgeS001G001082P07LogP4 q11EdgeS001G001082P07LogP3_exact hBridge19
theorem q11EdgeS001G001082P07LogP5_exact : (q11EdgeS001G001082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P07LogP5 := by
  have hBridge1 : q11EdgeS001G001082P07LogP5 = N3.frac (90515480354200842871872634215722863279285832423101980124994176918913506388947560847521392410836153048872815674649) (1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625) := rfl
  have hBridge2 : q11EdgeS001G001082P07LogP4 = N3.frac (2319414075644104233289177081342952277780904555850626080196344097568519947237858559246352481) (257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625) := rfl
  have hBridge3 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt4 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge8 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge10 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge9.trans hBridge8
  have hInt11 : (257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2319414075644104233289177081342952277780904555850626080196344097568519947237858559246352481 : Int) * (39025149198107103436729 : Int) * (1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625 : Int) = (90515480354200842871872634215722863279285832423101980124994176918913506388947560847521392410836153048872815674649 : Int) * 257514731917999738345404851715411262568757485811106926379232310352894106488989009879712066650390625 * 4005903837950233703325625 := rfl
  have hBridge15 : (q11EdgeS001G001082P07LogP4 * (q11EdgeS001G001082P07LogY ^ 2)) = N3.frac (90515480354200842871872634215722863279285832423101980124994176918913506388947560847521392410836153048872815674649) (1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90515480354200842871872634215722863279285832423101980124994176918913506388947560847521392410836153048872815674649 : Int) * 1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625 = (90515480354200842871872634215722863279285832423101980124994176918913506388947560847521392410836153048872815674649 : Int) * 1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625 := rfl
  have hBridge19 : (q11EdgeS001G001082P07LogP4 * (q11EdgeS001G001082P07LogY ^ 2)) = q11EdgeS001G001082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 4 q11EdgeS001G001082P07LogP4 q11EdgeS001G001082P07LogP5 q11EdgeS001G001082P07LogP4_exact hBridge19
theorem q11EdgeS001G001082P07LogP6_exact : (q11EdgeS001G001082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P07LogP6 := by
  have hBridge1 : q11EdgeS001G001082P07LogP6 = N3.frac (3532380125561020298155295540405750538226355387423412343956362242828039464225133065167657849677717169733172188121585961339879848620783121) (4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625) := rfl
  have hBridge2 : q11EdgeS001G001082P07LogP5 = N3.frac (90515480354200842871872634215722863279285832423101980124994176918913506388947560847521392410836153048872815674649) (1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625) := rfl
  have hBridge3 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hInt4 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge8 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge10 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge9.trans hBridge8
  have hInt11 : (1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90515480354200842871872634215722863279285832423101980124994176918913506388947560847521392410836153048872815674649 : Int) * (39025149198107103436729 : Int) * (4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625 : Int) = (3532380125561020298155295540405750538226355387423412343956362242828039464225133065167657849677717169733172188121585961339879848620783121 : Int) * 1031579252919040698574199745106965818835623689771632803825052978656561318705040997562538975259778970245392856693267822265625 * 4005903837950233703325625 := rfl
  have hBridge15 : (q11EdgeS001G001082P07LogP5 * (q11EdgeS001G001082P07LogY ^ 2)) = N3.frac (3532380125561020298155295540405750538226355387423412343956362242828039464225133065167657849677717169733172188121585961339879848620783121) (4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3532380125561020298155295540405750538226355387423412343956362242828039464225133065167657849677717169733172188121585961339879848620783121 : Int) * 4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625 = (3532380125561020298155295540405750538226355387423412343956362242828039464225133065167657849677717169733172188121585961339879848620783121 : Int) * 4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625 := rfl
  have hBridge19 : (q11EdgeS001G001082P07LogP5 * (q11EdgeS001G001082P07LogY ^ 2)) = q11EdgeS001G001082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07LogY ^ 2) 5 q11EdgeS001G001082P07LogP5 q11EdgeS001G001082P07LogP6 q11EdgeS001G001082P07LogP5_exact hBridge19
def q11EdgeS001G001082P07LogPositive : QI := ⟨((544368391045 : Rat) / 1099511627776), ((544368391047 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P07LogPositive_exact : logPos q11EdgeS001G001082P07LogArgument q11EdgeS001G001082P07LogK = q11EdgeS001G001082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P07LogArgument q11EdgeS001G001082P07LogK q11EdgeS001G001082P07LogDown q11EdgeS001G001082P07LogUp q11EdgeS001G001082P07LogY q11EdgeS001G001082P07LogH0 q11EdgeS001G001082P07LogP6 q11EdgeS001G001082P07LogPositive
    q11EdgeS001G001082P07LogDown_exact q11EdgeS001G001082P07LogUp_exact q11EdgeS001G001082P07LogY_exact q11EdgeS001G001082P07LogH0_exact q11EdgeS001G001082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P07LogDown = N3.frac (901963787499) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082P07LogUp = N3.frac (225490946875) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G001082P07LogY = N3.frac (-197547840277) (2001475415275) := rfl
  have hBridge7 : q11EdgeS001G001082P07LogH0 = N3.frac (102459933264036741240063254932997239952112626564672209903637447136416364069368991049358741692143638579357901009810944413203716) (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875) := rfl
  have hBridge8 : q11EdgeS001G001082P07LogP6 = N3.frac (3532380125561020298155295540405750538226355387423412343956362242828039464225133065167657849677717169733172188121585961339879848620783121) (4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901963787499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901963787498 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001475415275 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001475415274 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197547840277 : Int) * 1 < (0 : Int) * 2001475415275 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197547840276 rfl
  have hBridge16 : q11EdgeS001G001082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G001082P07LogY) = N3.frac (197547840277) (2001475415275) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197547840277) (2001475415275))
  have hInt18 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197547840277 : Int) * (102459933264036741240063254932997239952112626564672209903637447136416364069368991049358741692143638579357901009810944413203716 : Int) * (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 : Int) = (-20240738531236009426751594798880471094941788281312812932904387968220810919344787191995363327073292219816609817904109456906093178230869332 : Int) * 2001475415275 * 102126346038985029158845774765589616064726745287391647578680244886999570551799058758691358550718118054293892812633514404296875 := rfl
  have hBridge22 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0) = N3.frac (-20240738531236009426751594798880471094941788281312812932904387968220810919344787191995363327073292219816609817904109456906093178230869332) (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-20240738531236009426751594798880471094941788281312812932904387968220810919344787191995363327073292219816609817904109456906093178230869332 : Int) * (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 : Int) = (-40481477062472018853503189597760942189883576562625625865808775936441621838689574383990726654146584439633219635808218913812186356461738664 : Int) * 1 * 204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) = N3.frac (-40481477062472018853503189597760942189883576562625625865808775936441621838689574383990726654146584439633219635808218913812186356461738664) (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8270911593672293489420536073073176975486741667593251649249425660107154884860715570806050972897037299033732773219230162189476061274752482795314490795135498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197547840277 : Int) * (3532380125561020298155295540405750538226355387423412343956362242828039464225133065167657849677717169733172188121585961339879848620783121 : Int) * (8270911593672293489420536073073176975486741667593251649249425660107154884860715570806050972897037299033732773219230162189476061274752482795314490795135498046875 : Int) = (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517 : Int) * 2001475415275 * 4132407288418219958552688784574047620629343864271339094402419831445438679651840706672779579739191008052154987876724701374049487586081027984619140625 := rfl
  have hBridge32 : ((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) = N3.frac (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517) (8270911593672293489420536073073176975486741667593251649249425660107154884860715570806050972897037299033732773219230162189476061274752482795314490795135498046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001475415275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197547840277 : Int) * (-197547840277 : Int) * (4005903837950233703325625 : Int) = (39025149198107103436729 : Int) * 2001475415275 * 2001475415275 := rfl
  have hBridge37 : (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) = N3.frac (39025149198107103436729) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G001082P07LogY ^ 2) = (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogY) := pow_two q11EdgeS001G001082P07LogY
  have hBridge39 : (q11EdgeS001G001082P07LogY ^ 2) = N3.frac (39025149198107103436729) (4005903837950233703325625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4005903837950233703325625 - (39025149198107103436729 : Int) * 1) * (4005903837950233703325625 : Int) = (3966878688752126599888896 : Int) * 1 * 4005903837950233703325625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2)) = N3.frac (3966878688752126599888896) (4005903837950233703325625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8270911593672293489420536073073176975486741667593251649249425660107154884860715570806050972897037299033732773219230162189476061274752482795314490795135498046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4005903837950233703325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8190337128581645214619356294570846132171672759055625456228121320366404685952202564185065003571606419260279730088014865421573355463392624640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3966878688752126599888896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517 : Int) * 4005903837950233703325625 * (8190337128581645214619356294570846132171672759055625456228121320366404685952202564185065003571606419260279730088014865421573355463392624640000000000000000000000 : Int) = (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517 : Int) * 8270911593672293489420536073073176975486741667593251649249425660107154884860715570806050972897037299033732773219230162189476061274752482795314490795135498046875 * (3966878688752126599888896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))) = N3.frac (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517) (8190337128581645214619356294570846132171672759055625456228121320366404685952202564185065003571606419260279730088014865421573355463392624640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8190337128581645214619356294570846132171672759055625456228121320366404685952202564185065003571606419260279730088014865421573355463392624640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517 : Int) * (4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000 : Int) = (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517 : Int) * 1 * 8190337128581645214619356294570846132171672759055625456228121320366404685952202564185065003571606419260279730088014865421573355463392624640000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2)))) = N3.frac (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517) (4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G001082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G001082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G001082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G001082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((225490946875 : Int) * 1099511627776 - (901963787499 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G001082P07LogUp - q11EdgeS001G001082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901963787499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901963787499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901963787499 : Int) = (1 : Int) * 1099511627776 * (901963787499 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G001082P07LogUp - q11EdgeS001G001082P07LogDown) / q11EdgeS001G001082P07LogDown) = N3.frac (1) (901963787499) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-40481477062472018853503189597760942189883576562625625865808775936441621838689574383990726654146584439633219635808218913812186356461738664 : Int) * 4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000 - (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517 : Int) * 204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625) * (3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 : Int) = (-594759661660986885454118969024234104311919041713723419845467681245824509299064823976792289955780054060517842310008973554896284333799646023650406193463224330553 : Int) * 204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 * 4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) = N3.frac (-594759661660986885454118969024234104311919041713723419845467681245824509299064823976792289955780054060517842310008973554896284333799646023650406193463224330553) (3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G001082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-594759661660986885454118969024234104311919041713723419845467681245824509299064823976792289955780054060517842310008973554896284333799646023650406193463224330553 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000) * (3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 : Int) = (1486847004126675181800482249758560079976912762246760030917155257481896781702038331231571290630679125206433538429031146190391979686468143123456096607423639688903 : Int) * 3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) + ((q11EdgeS001G001082P07LogK : Rat) * L2.lo)) = N3.frac (1486847004126675181800482249758560079976912762246760030917155257481896781702038331231571290630679125206433538429031146190391979686468143123456096607423639688903) (3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-40481477062472018853503189597760942189883576562625625865808775936441621838689574383990726654146584439633219635808218913812186356461738664 : Int) * 4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000 + (697814064841977642877137241157805607097846836946558716294201634604147028855799242326811905114318947372429198127581660146696081245709402729965564517 : Int) * 204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625) * (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Int) = (-8921394924899451372385261027220214545373313902349698667269190926928895203524681125017056766005510948995252617807941160964637468483767376567350486041889122538921 : Int) * 204403370848895912575208830988637592593376773803481347059105491371646160918908682027405912870852467482184344114062001008722782135009765625 * 4095168564290822607309678147285423066085836379527812728114060660183202342976101282092532501785803209630139865044007432710786677731696312320000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) = N3.frac (-8921394924899451372385261027220214545373313902349698667269190926928895203524681125017056766005510948995252617807941160964637468483767376567350486041889122538921) (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901963787499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8921394924899451372385261027220214545373313902349698667269190926928895203524681125017056766005510948995252617807941160964637468483767376567350486041889122538921 : Int) * 901963787499 + (1 : Int) * 45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000) * (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Int) = (-8921394924849508287273045264605112134310325682173500974415604897897648477013450237602689983580299422083404123188811690636425193963658812087350486041889122538921 : Int) * 45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 * 901963787499 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) + ((q11EdgeS001G001082P07LogUp - q11EdgeS001G001082P07LogDown) / q11EdgeS001G001082P07LogDown)) = N3.frac (-8921394924849508287273045264605112134310325682173500974415604897897648477013450237602689983580299422083404123188811690636425193963658812087350486041889122538921) (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G001082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8921394924849508287273045264605112134310325682173500974415604897897648477013450237602689983580299422083404123188811690636425193963658812087350486041889122538921 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000) * (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Int) = (22302705061965422721591019871343999678702557836853890440750683383192976828012351757784778950989325381023884445416433940848830304855842106879065709426462497188439 : Int) * 45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) + ((q11EdgeS001G001082P07LogUp - q11EdgeS001G001082P07LogDown) / q11EdgeS001G001082P07LogDown)) + ((q11EdgeS001G001082P07LogK : Rat) * L2.hi)) = N3.frac (22302705061965422721591019871343999678702557836853890440750683383192976828012351757784778950989325381023884445416433940848830304855842106879065709426462497188439) (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544368391045 : Int) * 3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 ≤ (1486847004126675181800482249758560079976912762246760030917155257481896781702038331231571290630679125206433538429031146190391979686468143123456096607423639688903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 413939363769312891149964689304628140182446712660421551899140088069255388477643438755908803874987425962324942286739309679116226160665513139477319968255773769728 rfl
  have hInt115 : (1486847004126675181800482249758560079976912762246760030917155257481896781702038331231571290630679125206433538429031146190391979686468143123456096607423639688903 : Int) * 1099511627776 < ((544368391045 : Int)+1) * 3003123613813269912027097308009310248462946678320396000616977817467681718182474273534523834642922353728769234365605450654576897003243962368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2589184250043957020877132618704682108280499965659974448717837729398426329704830834778615030767934927766444292078866140975460670842578449228522680031744226230271 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) + ((q11EdgeS001G001082P07LogK : Rat) * L2.lo))) = N3.frac (544368391045) 1099511627776 := root129_rdn_cert (544368391045 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544368391047 : Int)-1) * 45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 < (22302705061965422721591019871343999678702557836853890440750683383192976828012351757784778950989325381023884445416433940848830304855842106879065709426462497188439 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32954842029784430564811546420478699553545013066588402949586147039575220046690593304027910827121806212901359066675313574557649404613922995634007653078388298481663 rfl
  have hInt119 : (22302705061965422721591019871343999678702557836853890440750683383192976828012351757784778950989325381023884445416433940848830304855842106879065709426462497188439 : Int) * 1099511627776 ≤ (544368391047 : Int) * 45046854207199048680406459620139653726944200174805940009254667262015225772737114103017857519643835305931538515484081759818653455048659435520000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12092012177414618115594913199660954173399187108217537059668520222440005726046520798989946692522029093030179448808768185261004050434736439885992346921611701518336 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) + ((q11EdgeS001G001082P07LogUp - q11EdgeS001G001082P07LogDown) / q11EdgeS001G001082P07LogDown)) + ((q11EdgeS001G001082P07LogK : Rat) * L2.hi))) = N3.frac (544368391047) 1099511627776 := root129_rup_cert (544368391047 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G001082P07LogPositive.lo = N3.frac (544368391045) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G001082P07LogPositive.hi = N3.frac (544368391047) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544368391045 : Int) * 1099511627776 = (544368391045 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) + ((q11EdgeS001G001082P07LogK : Rat) * L2.lo))) = q11EdgeS001G001082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544368391047 : Int) * 1099511627776 = (544368391047 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G001082P07LogY * q11EdgeS001G001082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G001082P07LogY) * q11EdgeS001G001082P07LogP6) / ((1 : Rat) - (q11EdgeS001G001082P07LogY ^ 2))))) + ((q11EdgeS001G001082P07LogUp - q11EdgeS001G001082P07LogDown) / q11EdgeS001G001082P07LogDown)) + ((q11EdgeS001G001082P07LogK : Rat) * L2.hi))) = q11EdgeS001G001082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G001082P07LogValue : QI := ⟨((544368391045 : Rat) / 1099511627776), ((544368391047 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082P07LogValue_exact : logI q11EdgeS001G001082P07LogArgument = q11EdgeS001G001082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P07LogArgument q11EdgeS001G001082P07LogK q11EdgeS001G001082P07LogPositive q11EdgeS001G001082P07LogValue q11EdgeS001G001082P07LogK_exact q11EdgeS001G001082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P07LogArgument = N3.frac (1027494373170371031714513806224559703929) (626267942478689510399370833448469140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (626267942478689510399370833448469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626267942478689510399370833448469140624 rfl
  have hInt7 : (0 : Int) * 626267942478689510399370833448469140625 < (1027494373170371031714513806224559703929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1027494373170371031714513806224559703928 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P07LogPositive.lo = N3.frac (544368391045) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082P07LogPositive.hi = N3.frac (544368391047) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G001082P07LogValue.lo = N3.frac (544368391045) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082P07LogValue.hi = N3.frac (544368391047) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (544368391045 : Int) * 1099511627776 = (544368391045 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082P07LogPositive.lo = q11EdgeS001G001082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (544368391047 : Int) * 1099511627776 = (544368391047 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G001082P07LogPositive.hi = q11EdgeS001G001082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P07AtanMagnitude : Rat := ((744248343704592161 : Rat) / 42392766250000000)
def q11EdgeS001G001082P07AtanReduced : Rat := ((42392766250000000 : Rat) / 744248343704592161)
def q11EdgeS001G001082P07AtanRatio : Rat := ((42392766250000000 : Rat) / 744248343704592161)
def q11EdgeS001G001082P07AtanDown : Rat := ((7828593073 : Rat) / 137438953472)
def q11EdgeS001G001082P07AtanUp : Rat := ((62628744585 : Rat) / 1099511627776)
def q11EdgeS001G001082P07AtanIndex : Nat := 0
theorem q11EdgeS001G001082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P07AtanArgument = q11EdgeS001G001082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P07AtanArgument = N3.frac (744248343704592161) (42392766250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42392766250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42392766249999999 rfl
  have hInt5 : (0 : Int) * 42392766250000000 ≤ (744248343704592161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 744248343704592161 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P07AtanMagnitude = N3.frac (744248343704592161) (42392766250000000) := rfl
  have hInt8 : (42392766250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42392766250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (744248343704592161 : Int) * 42392766250000000 = (744248343704592161 : Int) * 42392766250000000 := rfl
  have hBridge11 : q11EdgeS001G001082P07AtanArgument = q11EdgeS001G001082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P07AtanMagnitude = q11EdgeS001G001082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P07AtanMagnitude = N3.frac (744248343704592161) (42392766250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (42392766250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42392766249999999 rfl
  have hInt5 : (1 : Int) * 42392766250000000 < (744248343704592161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701855577454592160 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (42392766250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 42392766250000000 * (744248343704592161 : Int) = (42392766250000000 : Int) * 1 * (744248343704592161 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P07AtanMagnitude) = N3.frac (42392766250000000) (744248343704592161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P07AtanReduced = N3.frac (42392766250000000) (744248343704592161) := rfl
  have hInt14 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (42392766250000000 : Int) * 744248343704592161 = (42392766250000000 : Int) * 744248343704592161 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P07AtanMagnitude) = q11EdgeS001G001082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P07AtanIndex_exact : atIdx q11EdgeS001G001082P07AtanReduced = q11EdgeS001G001082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P07AtanReduced = N3.frac (42392766250000000) (744248343704592161) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (744248343704592161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 744248343704592160 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (42392766250000000 : Int) * 8 < (1 : Int) * 744248343704592161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405106213704592160 rfl
  have hBridge13 : q11EdgeS001G001082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P07AtanIndex]
theorem q11EdgeS001G001082P07AtanRatio_exact : (q11EdgeS001G001082P07AtanReduced - (q11EdgeS001G001082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P07AtanReduced * ((q11EdgeS001G001082P07AtanIndex : Rat) / 4)) = q11EdgeS001G001082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P07AtanReduced = N3.frac (42392766250000000) (744248343704592161) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((42392766250000000 : Int) * 1 - (0 : Int) * 744248343704592161) * (744248343704592161 : Int) = (42392766250000000 : Int) * 744248343704592161 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P07AtanReduced - ((q11EdgeS001G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (42392766250000000) (744248343704592161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42392766250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 744248343704592161 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P07AtanReduced * ((q11EdgeS001G001082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P07AtanReduced * ((q11EdgeS001G001082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (42392766250000000 : Int) * 1 * (744248343704592161 : Int) = (42392766250000000 : Int) * 744248343704592161 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P07AtanReduced - ((q11EdgeS001G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P07AtanReduced * ((q11EdgeS001G001082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (42392766250000000) (744248343704592161) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P07AtanRatio = N3.frac (42392766250000000) (744248343704592161) := rfl
  have hInt35 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (744248343704592161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (42392766250000000 : Int) * 744248343704592161 = (42392766250000000 : Int) * 744248343704592161 := rfl
  have hBridge38 : ((q11EdgeS001G001082P07AtanReduced - ((q11EdgeS001G001082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P07AtanReduced * ((q11EdgeS001G001082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P07AtanDown_exact : rdn q11EdgeS001G001082P07AtanRatio = q11EdgeS001G001082P07AtanDown := by
  have hBridge1 : q11EdgeS001G001082P07AtanRatio = N3.frac (42392766250000000) (744248343704592161) := rfl
  have hInt2 : 0 < (744248343704592161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62628744584 : Int) * 744248343704592161 ≤ (42392766250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525028560842393976 rfl
  have hInt4 : (42392766250000000 : Int) * 1099511627776 < ((62628744584 : Int)+1) * 744248343704592161 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219219782862198184 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P07AtanRatio) = N3.frac (62628744584) 1099511627776 := root129_rdn_cert (62628744584 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62628744584 : Int) * 137438953472 = (7828593073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P07AtanRatio) = q11EdgeS001G001082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P07AtanUp_exact : rup q11EdgeS001G001082P07AtanRatio = q11EdgeS001G001082P07AtanUp := by
  have hBridge1 : q11EdgeS001G001082P07AtanRatio = N3.frac (42392766250000000) (744248343704592161) := rfl
  have hInt2 : 0 < (744248343704592161 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62628744585 : Int)-1) * 744248343704592161 < (42392766250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 525028560842393975 rfl
  have hInt4 : (42392766250000000 : Int) * 1099511627776 ≤ (62628744585 : Int) * 744248343704592161 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219219782862198185 rfl
  have hBridge5 : (rup q11EdgeS001G001082P07AtanRatio) = N3.frac (62628744585) 1099511627776 := root129_rup_cert (62628744585 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P07AtanUp = N3.frac (62628744585) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62628744585 : Int) * 1099511627776 = (62628744585 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P07AtanRatio) = q11EdgeS001G001082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P07AtanH0 : Rat := ((1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331 : Rat) / (495 * 2 ^ 370))
def q11EdgeS001G001082P07AtanH1 : Rat := ((20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181 : Rat) / (495 * 2 ^ 296))
def q11EdgeS001G001082P07AtanH2 : Rat := ((665716199999925821486248228114600580217342141665513203956962364325171 : Rat) / (495 * 2 ^ 222))
def q11EdgeS001G001082P07AtanH3 : Rat := ((35235475957555241048050776402915277510329693055 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G001082P07AtanH4 : Rat := ((207232543420740777152663 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G001082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P07AtanP1 : Rat := ((61286869502623583329 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G001082P07AtanP2 : Rat := ((3756080373431612668220480320484206722241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G001082P07AtanP3 : Rat := ((230198407687868902621894648146762214462201856513761221120289 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G001082P07AtanP4 : Rat := ((14108139771678162872868503432175359874548143954006764404342149744103372924062081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G001082P07AtanP5 : Rat := ((864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G001082P07AtanP6 : Rat := ((52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G001082P07AtanH6_exact : hsum (-q11EdgeS001G001082P07AtanDown ^ 2) 6 0 = q11EdgeS001G001082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge8 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (-61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P07AtanH5_exact : hsum (-q11EdgeS001G001082P07AtanDown ^ 2) 5 1 = q11EdgeS001G001082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge8 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (-61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-61286869502623583329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH6)) = q11EdgeS001G001082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P07AtanDown ^ 2) 5 0 q11EdgeS001G001082P07AtanH6 q11EdgeS001G001082P07AtanH5 q11EdgeS001G001082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_981cf3e43781628c : q11EdgeS001G001082P07AtanH4 = N3.frac (207232543420740777152663) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanH4_exact : hsum (-q11EdgeS001G001082P07AtanDown ^ 2) 4 2 = q11EdgeS001G001082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge8 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (-61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P07AtanH4 = N3.frac (207232543420740777152663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_981cf3e43781628c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-61286869502623583329 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-61286869502623583329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH5) = N3.frac (-61286869502623583329) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-61286869502623583329 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207232543420740777152663 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH5)) = N3.frac (207232543420740777152663) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207232543420740777152663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207232543420740777152663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH5)) = q11EdgeS001G001082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P07AtanDown ^ 2) 4 1 q11EdgeS001G001082P07AtanH5 q11EdgeS001G001082P07AtanH4 q11EdgeS001G001082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1aa161ef0b4f0cdc : q11EdgeS001G001082P07AtanH3 = N3.frac (35235475957555241048050776402915277510329693055) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanH3_exact : hsum (-q11EdgeS001G001082P07AtanDown ^ 2) 3 3 = q11EdgeS001G001082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge8 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (-61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P07AtanH3 = N3.frac (35235475957555241048050776402915277510329693055) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1aa161ef0b4f0cdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P07AtanH4 = N3.frac (207232543420740777152663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_981cf3e43781628c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-61286869502623583329 : Int) * (207232543420740777152663 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-12700633845323715448828762994246730734755127 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH4) = N3.frac (-12700633845323715448828762994246730734755127) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-12700633845323715448828762994246730734755127 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35235475957555241048050776402915277510329693055 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH4)) = N3.frac (35235475957555241048050776402915277510329693055) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35235475957555241048050776402915277510329693055 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35235475957555241048050776402915277510329693055 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH4)) = q11EdgeS001G001082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P07AtanDown ^ 2) 3 2 q11EdgeS001G001082P07AtanH4 q11EdgeS001G001082P07AtanH3 q11EdgeS001G001082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c469caa8dc9bbc76 : q11EdgeS001G001082P07AtanH2 = N3.frac (665716199999925821486248228114600580217342141665513203956962364325171) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanH2_exact : hsum (-q11EdgeS001G001082P07AtanDown ^ 2) 2 4 = q11EdgeS001G001082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge8 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (-61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P07AtanH2 = N3.frac (665716199999925821486248228114600580217342141665513203956962364325171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c469caa8dc9bbc76
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P07AtanH3 = N3.frac (35235475957555241048050776402915277510329693055) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1aa161ef0b4f0cdc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-61286869502623583329 : Int) * (35235475957555241048050776402915277510329693055 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-308496002410502686352079057827055791035436558473192990070397868585 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH3) = N3.frac (-308496002410502686352079057827055791035436558473192990070397868585) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-308496002410502686352079057827055791035436558473192990070397868585 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (665716199999925821486248228114600580217342141665513203956962364325171 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH3)) = N3.frac (665716199999925821486248228114600580217342141665513203956962364325171) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (665716199999925821486248228114600580217342141665513203956962364325171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (665716199999925821486248228114600580217342141665513203956962364325171 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH3)) = q11EdgeS001G001082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P07AtanDown ^ 2) 2 3 q11EdgeS001G001082P07AtanH3 q11EdgeS001G001082P07AtanH2 q11EdgeS001G001082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2ee0c3bd318a40cf : q11EdgeS001G001082P07AtanH1 = N3.frac (20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanH1_exact : hsum (-q11EdgeS001G001082P07AtanDown ^ 2) 1 5 = q11EdgeS001G001082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge8 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (-61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P07AtanH1 = N3.frac (20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2ee0c3bd318a40cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P07AtanH2 = N3.frac (665716199999925821486248228114600580217342141665513203956962364325171) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c469caa8dc9bbc76
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-61286869502623583329 : Int) * (665716199999925821486248228114600580217342141665513203956962364325171 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-40799661875177915755273026387553707658441784656856766421000032774939073934708442970674259 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH2) = N3.frac (-40799661875177915755273026387553707658441784656856766421000032774939073934708442970674259) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-40799661875177915755273026387553707658441784656856766421000032774939073934708442970674259 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH2)) = N3.frac (20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH2)) = q11EdgeS001G001082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P07AtanDown ^ 2) 1 4 q11EdgeS001G001082P07AtanH2 q11EdgeS001G001082P07AtanH1 q11EdgeS001G001082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e59be6cc235f2736 : q11EdgeS001G001082P07AtanH0 = N3.frac (1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanH0_exact : hsum (-q11EdgeS001G001082P07AtanDown ^ 2) 0 6 = q11EdgeS001G001082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge8 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (-61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P07AtanH0 = N3.frac (1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e59be6cc235f2736
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P07AtanH1 = N3.frac (20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_2ee0c3bd318a40cf
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-61286869502623583329 : Int) * (20966133844074209848888073135334158578184826025023110818264198351192118079874701339545611181 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-1284948708876315846551313840750070773538314438765763179843012111254144009701608325618765818590973713429587601549 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH1) = N3.frac (-1284948708876315846551313840750070773538314438765763179843012111254144009701608325618765818590973713429587601549) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-1284948708876315846551313840750070773538314438765763179843012111254144009701608325618765818590973713429587601549 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH1)) = N3.frac (1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P07AtanDown ^ 2)) * q11EdgeS001G001082P07AtanH1)) = q11EdgeS001G001082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P07AtanDown ^ 2) 0 5 q11EdgeS001G001082P07AtanH1 q11EdgeS001G001082P07AtanH0 q11EdgeS001G001082P07AtanH1_exact hBridge33
theorem q11EdgeS001G001082P07AtanP0_exact : (q11EdgeS001G001082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_951024bc6ffa3604 : q11EdgeS001G001082P07AtanP1 = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanP1_exact : (q11EdgeS001G001082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P07AtanP1 = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_951024bc6ffa3604
  have hBridge2 : q11EdgeS001G001082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge10 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (61286869502623583329 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P07AtanP0 * (q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61286869502623583329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (61286869502623583329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P07AtanP0 * (q11EdgeS001G001082P07AtanDown ^ 2)) = q11EdgeS001G001082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07AtanDown ^ 2) 0 q11EdgeS001G001082P07AtanP0 q11EdgeS001G001082P07AtanP1 q11EdgeS001G001082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_871e8cb9c0c7ed9c : q11EdgeS001G001082P07AtanP2 = N3.frac (3756080373431612668220480320484206722241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanP2_exact : (q11EdgeS001G001082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P07AtanP2 = N3.frac (3756080373431612668220480320484206722241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_871e8cb9c0c7ed9c
  have hBridge2 : q11EdgeS001G001082P07AtanP1 = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_951024bc6ffa3604
  have hBridge3 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge10 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61286869502623583329 : Int) * (61286869502623583329 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3756080373431612668220480320484206722241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P07AtanP1 * (q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (3756080373431612668220480320484206722241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3756080373431612668220480320484206722241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3756080373431612668220480320484206722241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P07AtanP1 * (q11EdgeS001G001082P07AtanDown ^ 2)) = q11EdgeS001G001082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07AtanDown ^ 2) 1 q11EdgeS001G001082P07AtanP1 q11EdgeS001G001082P07AtanP2 q11EdgeS001G001082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3fb83897e9227de : q11EdgeS001G001082P07AtanP3 = N3.frac (230198407687868902621894648146762214462201856513761221120289) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanP3_exact : (q11EdgeS001G001082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P07AtanP3 = N3.frac (230198407687868902621894648146762214462201856513761221120289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f3fb83897e9227de
  have hBridge2 : q11EdgeS001G001082P07AtanP2 = N3.frac (3756080373431612668220480320484206722241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_871e8cb9c0c7ed9c
  have hBridge3 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge10 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3756080373431612668220480320484206722241 : Int) * (61286869502623583329 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (230198407687868902621894648146762214462201856513761221120289 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P07AtanP2 * (q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (230198407687868902621894648146762214462201856513761221120289) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230198407687868902621894648146762214462201856513761221120289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (230198407687868902621894648146762214462201856513761221120289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P07AtanP2 * (q11EdgeS001G001082P07AtanDown ^ 2)) = q11EdgeS001G001082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07AtanDown ^ 2) 2 q11EdgeS001G001082P07AtanP2 q11EdgeS001G001082P07AtanP3 q11EdgeS001G001082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_992f850f6ddae6bb : q11EdgeS001G001082P07AtanP4 = N3.frac (14108139771678162872868503432175359874548143954006764404342149744103372924062081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanP4_exact : (q11EdgeS001G001082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P07AtanP4 = N3.frac (14108139771678162872868503432175359874548143954006764404342149744103372924062081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_992f850f6ddae6bb
  have hBridge2 : q11EdgeS001G001082P07AtanP3 = N3.frac (230198407687868902621894648146762214462201856513761221120289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f3fb83897e9227de
  have hBridge3 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge10 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230198407687868902621894648146762214462201856513761221120289 : Int) * (61286869502623583329 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (14108139771678162872868503432175359874548143954006764404342149744103372924062081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P07AtanP3 * (q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (14108139771678162872868503432175359874548143954006764404342149744103372924062081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14108139771678162872868503432175359874548143954006764404342149744103372924062081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (14108139771678162872868503432175359874548143954006764404342149744103372924062081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P07AtanP3 * (q11EdgeS001G001082P07AtanDown ^ 2)) = q11EdgeS001G001082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07AtanDown ^ 2) 3 q11EdgeS001G001082P07AtanP3 q11EdgeS001G001082P07AtanP4 q11EdgeS001G001082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_954bfefd4410b0b7 : q11EdgeS001G001082P07AtanP5 = N3.frac (864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanP5_exact : (q11EdgeS001G001082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P07AtanP5 = N3.frac (864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_954bfefd4410b0b7
  have hBridge2 : q11EdgeS001G001082P07AtanP4 = N3.frac (14108139771678162872868503432175359874548143954006764404342149744103372924062081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_992f850f6ddae6bb
  have hBridge3 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge10 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14108139771678162872868503432175359874548143954006764404342149744103372924062081 : Int) * (61286869502623583329 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P07AtanP4 * (q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P07AtanP4 * (q11EdgeS001G001082P07AtanDown ^ 2)) = q11EdgeS001G001082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07AtanDown ^ 2) 4 q11EdgeS001G001082P07AtanP4 q11EdgeS001G001082P07AtanP5 q11EdgeS001G001082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64dbd71be563e6f5 : q11EdgeS001G001082P07AtanP6 = N3.frac (52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanP6_exact : (q11EdgeS001G001082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P07AtanP6 = N3.frac (52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_64dbd71be563e6f5
  have hBridge2 : q11EdgeS001G001082P07AtanP5 = N3.frac (864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_954bfefd4410b0b7
  have hBridge3 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7828593073 : Int) * (7828593073 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (61286869502623583329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P07AtanDown ^ 2) = (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanDown) := pow_two q11EdgeS001G001082P07AtanDown
  have hBridge10 : (q11EdgeS001G001082P07AtanDown ^ 2) = N3.frac (61286869502623583329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (864643721111613244297413754974637933760803026347866614051786854560784490187477393401668758672647649 : Int) * (61286869502623583329 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P07AtanP5 * (q11EdgeS001G001082P07AtanDown ^ 2)) = N3.frac (52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P07AtanP5 * (q11EdgeS001G001082P07AtanDown ^ 2)) = q11EdgeS001G001082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P07AtanDown ^ 2) 5 q11EdgeS001G001082P07AtanP5 q11EdgeS001G001082P07AtanP6 q11EdgeS001G001082P07AtanP5_exact hBridge19
def q11EdgeS001G001082P07AtanSeries : QI := ⟨((2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Rat) / (6435 * 2 ^ 481)), ((2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G001082P07AtanShifted : QI := ⟨((2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Rat) / (6435 * 2 ^ 481)), ((2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G001082P07AtanPositive : QI := ⟨((1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877 : Rat) / (122737884521484375 * 2 ^ 481)), ((1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS001G001082P07AtanValue : QI := ⟨((1664547683027 : Rat) / 1099511627776), ((1664547683029 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6e62d7791549eab6 : q11EdgeS001G001082P07AtanSeries.lo = N3.frac (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3bcf1e899689f1c : q11EdgeS001G001082P07AtanSeries.hi = N3.frac (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanSeries_exact : atser q11EdgeS001G001082P07AtanRatio = q11EdgeS001G001082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P07AtanRatio q11EdgeS001G001082P07AtanDown q11EdgeS001G001082P07AtanUp q11EdgeS001G001082P07AtanH0 q11EdgeS001G001082P07AtanP6 q11EdgeS001G001082P07AtanSeries
    q11EdgeS001G001082P07AtanDown_exact q11EdgeS001G001082P07AtanUp_exact q11EdgeS001G001082P07AtanH0_exact q11EdgeS001G001082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P07AtanDown = N3.frac (7828593073) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G001082P07AtanUp = N3.frac (62628744585) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P07AtanH0 = N3.frac (1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e59be6cc235f2736
  have hBridge7 : q11EdgeS001G001082P07AtanP6 = N3.frac (52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_64dbd71be563e6f5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (7828593073 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7828593073 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (7828593073 : Int) * (1189144315647524270706068611059829081662647655951883412884268635538991966640391119497260982482680586479397613033331 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (9309326952275534015248905547605709137268154762224601707409384390851714131443613000106972569937087581784189610605469584716163 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanH0) = N3.frac (9309326952275534015248905547605709137268154762224601707409384390851714131443613000106972569937087581784189610605469584716163) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7828593073 : Int) * (52991306902030300689960169844669909901514730191812611872377737800624224002030979349225864068890542439778488040207443521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (414847378142451501617529306291886342626532328987088174618133918185377055098300062864755647362156095339262391125981337831539330033 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanP6) = N3.frac (414847378142451501617529306291886342626532328987088174618133918185377055098300062864755647362156095339262391125981337831539330033) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (414847378142451501617529306291886342626532328987088174618133918185377055098300062864755647362156095339262391125981337831539330033 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (414847378142451501617529306291886342626532328987088174618133918185377055098300062864755647362156095339262391125981337831539330033 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanP6) / (13 : Rat)) = N3.frac (414847378142451501617529306291886342626532328987088174618133918185377055098300062864755647362156095339262391125981337831539330033) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((9309326952275534015248905547605709137268154762224601707409384390851714131443613000106972569937087581784189610605469584716163 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (414847378142451501617529306291886342626532328987088174618133918185377055098300062864755647362156095339262391125981337831539330033 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanH0) - ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanP6) / (13 : Rat))) = N3.frac (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((9309326952275534015248905547605709137268154762224601707409384390851714131443613000106972569937087581784189610605469584716163 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (414847378142451501617529306291886342626532328987088174618133918185377055098300062864755647362156095339262391125981337831539330033 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2286026786030052573979526856616250094278212426269000401578966858038279861665371015216176577697797182024694703986876191602252308870127287889257125631 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanH0) + ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanP6) / (13 : Rat))) = N3.frac (2286026786030052573979526856616250094278212426269000401578966858038279861665371015216176577697797182024694703986876191602252308870127287889257125631) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62628744585 : Int) * 137438953472 - (7828593073 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G001082P07AtanUp - q11EdgeS001G001082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2286026786030052573979526856616250094278212426269000401578966858038279861665371015216176577697797182024694703986876191602252308870127287889257125631 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanH0) + ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P07AtanUp - q11EdgeS001G001082P07AtanDown)) = N3.frac (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P07AtanSeries.lo = N3.frac (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e62d7791549eab6
  have hBridge52 : q11EdgeS001G001082P07AtanSeries.hi = N3.frac (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3bcf1e899689f1c
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanH0) - ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanP6) / (13 : Rat))) = q11EdgeS001G001082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanH0) + ((q11EdgeS001G001082P07AtanDown * q11EdgeS001G001082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P07AtanUp - q11EdgeS001G001082P07AtanDown)) = q11EdgeS001G001082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0ea5ac1fd14b947c : q11EdgeS001G001082P07AtanShifted.lo = N3.frac (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8adfbdcc1e77ce74 : q11EdgeS001G001082P07AtanShifted.hi = N3.frac (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanShifted_exact : atanS q11EdgeS001G001082P07AtanReduced = q11EdgeS001G001082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P07AtanReduced q11EdgeS001G001082P07AtanRatio q11EdgeS001G001082P07AtanIndex q11EdgeS001G001082P07AtanSeries q11EdgeS001G001082P07AtanShifted
    q11EdgeS001G001082P07AtanIndex_exact q11EdgeS001G001082P07AtanRatio_exact q11EdgeS001G001082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P07AtanSeries.lo = N3.frac (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6e62d7791549eab6
  have hBridge5 : q11EdgeS001G001082P07AtanSeries.hi = N3.frac (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a3bcf1e899689f1c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P07AtanSeries.lo) = N3.frac (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P07AtanSeries.hi) = N3.frac (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P07AtanShifted.lo = N3.frac (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0ea5ac1fd14b947c
  have hBridge17 : q11EdgeS001G001082P07AtanShifted.hi = N3.frac (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8adfbdcc1e77ce74
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P07AtanSeries.lo) = q11EdgeS001G001082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P07AtanSeries.hi) = q11EdgeS001G001082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c370a0b14964c8b8 : q11EdgeS001G001082P07AtanPositive.lo = N3.frac (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12459001e09304ca : q11EdgeS001G001082P07AtanPositive.hi = N3.frac (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G001082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P07AtanPositive_exact : atanP q11EdgeS001G001082P07AtanMagnitude = q11EdgeS001G001082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P07AtanMagnitude q11EdgeS001G001082P07AtanReduced q11EdgeS001G001082P07AtanShifted q11EdgeS001G001082P07AtanPositive
    q11EdgeS001G001082P07AtanReduced_exact q11EdgeS001G001082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P07AtanMagnitude = N3.frac (744248343704592161) (42392766250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42392766250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42392766249999999 rfl
  have hInt7 : (1 : Int) * 42392766250000000 < (744248343704592161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 701855577454592160 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt16 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := rfl
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS001G001082P07AtanShifted.lo = N3.frac (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0ea5ac1fd14b947c
  have hBridge24 : q11EdgeS001G001082P07AtanShifted.hi = N3.frac (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8adfbdcc1e77ce74
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (2286026786066593255157981781152850865401332029226544793422895699584462591600741435677189981108766239925812426989872338684567331174832718838320682751 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P07AtanShifted.hi) = N3.frac (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (2286026786030052163280622495589263492924199197301521201311961160820986989712792011692892030380734945916603815452341805732485094148602834665320392961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P07AtanShifted.lo) = N3.frac (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P07AtanPositive.lo = N3.frac (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c370a0b14964c8b8
  have hBridge46 : q11EdgeS001G001082P07AtanPositive.hi = N3.frac (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12459001e09304ca
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P07AtanShifted.hi) = q11EdgeS001G001082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P07AtanShifted.lo) = q11EdgeS001G001082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P07AtanValue_exact : atanI q11EdgeS001G001082P07AtanArgument = q11EdgeS001G001082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P07AtanArgument q11EdgeS001G001082P07AtanMagnitude q11EdgeS001G001082P07AtanPositive q11EdgeS001G001082P07AtanValue
    q11EdgeS001G001082P07AtanMagnitude_exact q11EdgeS001G001082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P07AtanArgument = N3.frac (744248343704592161) (42392766250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42392766250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42392766249999999 rfl
  have hInt7 : (0 : Int) * 42392766250000000 ≤ (744248343704592161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 744248343704592161 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P07AtanPositive.lo = N3.frac (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c370a0b14964c8b8
  have hBridge10 : q11EdgeS001G001082P07AtanPositive.hi = N3.frac (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_12459001e09304ca
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1664547683027 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 77228143777343448123154222350187961107653368871259439508090746806836291116221632337380705470968266046990866376498665432492982230278976195540488199138270408343552 rfl
  have hInt13 : (1160120128475744916420329176170731305567032089886952903399750675987992770799770524303768727213745107677195575836266692532249887965051967011463729644721520606434877 : Int) * 1099511627776 < ((1664547683027 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 689085482370247570894659581273737254708547995571531139554511297687383188990330177563825111683480084264802892083212471131083057026626393217681911800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P07AtanPositive.lo) = N3.frac (1664547683027) 1099511627776 := root129_rdn_cert (1664547683027 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1664547683029 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77236760970483945850158859084878612480842875757593072071916940882781905824578178060913883391287105590188080585230366781407294893995253293653389058772085415870463 rfl
  have hInt17 : (1160120128476441882440498316123894862096392643888994030488027669343628728430800343302795800542165426503183397592051037039395142101020984047068633190577275480844739 : Int) * 1099511627776 ≤ (1664547683029 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 689076865177107073167654944539046603335358488685197506990685103611437574281973631840291933763161244721605677874480769782168744362910116119569010941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS001G001082P07AtanPositive.hi) = N3.frac (1664547683029) 1099511627776 := root129_rup_cert (1664547683029 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P07AtanValue.lo = N3.frac (1664547683027) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082P07AtanValue.hi = N3.frac (1664547683029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664547683027 : Int) * 1099511627776 = (1664547683027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P07AtanPositive.lo) = q11EdgeS001G001082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664547683029 : Int) * 1099511627776 = (1664547683029 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P07AtanPositive.hi) = q11EdgeS001G001082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P07 : EV := ⟨⟨((-936746628101 : Rat) / 1099511627776), ((-936746628099 : Rat) / 1099511627776)⟩, ⟨((544368391045 : Rat) / 2199023255552), ((544368391047 : Rat) / 2199023255552)⟩, ⟨((1664547683027 : Rat) / 1099511627776), ((1664547683029 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082P07AtU_exact : edge q11EdgeS001G001082P07U q11EdgeS001G001082Y = q11EdgeS001G001082P07 := by
  refine q11Edge082_exact q11EdgeS001G001082P07U q11EdgeS001G001082Y q11EdgeS001G001082P07LogArgument q11EdgeS001G001082P07AtanArgument q11EdgeS001G001082P07LogValue q11EdgeS001G001082P07AtanValue q11EdgeS001G001082P07
    q11EdgeS001G001082P07LogArgument_exact q11EdgeS001G001082P07AtanArgument_exact q11EdgeS001G001082P07LogValue_exact q11EdgeS001G001082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P07U = N3.frac (32002678779297462923) (25025346001178275625) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := rfl
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt13 : 0 < (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt17 : 0 < (25025346001178275625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25025346001178275624 rfl
  have hInt18 : (0 : Int) * 25025346001178275625 ≤ (32002678779297462923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32002678779297462923 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P07LogValue.lo = N3.frac (544368391045) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082P07LogValue.hi = N3.frac (544368391047) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (544368391045 : Int) * (2199023255552 : Int) = (544368391045 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.lo) = N3.frac (544368391045) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (544368391047 : Int) * (2199023255552 : Int) = (544368391047 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.hi) = N3.frac (544368391047) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P07AtanValue.lo = N3.frac (1664547683027) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082P07AtanValue.hi = N3.frac (1664547683029) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((544368391045 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654654864507 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1654654864507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25025346001178275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55031317834826276492825067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32002678779297462923 : Int) * (-1654654864507 : Int) * (55031317834826276492825067520000 : Int) = (-52953388119419487669505421173961 : Int) * 25025346001178275625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.lo) - (1 : Rat))) = N3.frac (-52953388119419487669505421173961) (55031317834826276492825067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1664547683027 : Int) * (343945736467664228080156672 : Int) = (37928569700716703098328125 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P07AtanValue.lo) = N3.frac (37928569700716703098328125) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55031317834826276492825067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55031317834826276492825067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-52953388119419487669505421173961 : Int) * 343945736467664228080156672 + (37928569700716703098328125 : Int) * 55031317834826276492825067520000) * (55031317834826276492825067520000 : Int) = (-46884816967304815173772921173961 : Int) * 55031317834826276492825067520000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P07AtanValue.lo)) = N3.frac (-46884816967304815173772921173961) (55031317834826276492825067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((544368391047 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1654654864505 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1654654864505) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25025346001178275625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11006263566965255298565013504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32002678779297462923 : Int) * (-1654654864505 : Int) * (11006263566965255298565013504000 : Int) = (-10590677623871096462389365249623 : Int) * 25025346001178275625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.hi) - (1 : Rat))) = N3.frac (-10590677623871096462389365249623) (11006263566965255298565013504000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (3405403331363012159209472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1664547683029 : Int) * (3405403331363012159209472 : Int) = (375530393076854211109375 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P07AtanValue.hi) = N3.frac (375530393076854211109375) (3405403331363012159209472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11006263566965255298565013504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (3405403331363012159209472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11006263566965255298565013504000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10590677623871096462389365249623 : Int) * 3405403331363012159209472 + (375530393076854211109375 : Int) * 11006263566965255298565013504000) * (11006263566965255298565013504000 : Int) = (-9376963393446703652083865249623 : Int) * 11006263566965255298565013504000 * 3405403331363012159209472 := rfl
  have hBridge77 : ((q11EdgeS001G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P07AtanValue.hi)) = N3.frac (-9376963393446703652083865249623) (11006263566965255298565013504000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55031317834826276492825067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-936746628101 : Int) * 55031317834826276492825067520000 ≤ (-46884816967304815173772921173961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26797468489113255635258403979264 rfl
  have hInt80 : (-46884816967304815173772921173961 : Int) * 1099511627776 < ((-936746628101 : Int)+1) * 55031317834826276492825067520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28233849345713020857566663540735 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P07AtanValue.lo))) = N3.frac (-936746628101) 1099511627776 := root129_rdn_cert (-936746628101 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11006263566965255298565013504000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-936746628099 : Int)-1) * 11006263566965255298565013504000 < (-9376963393446703652083865249623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10031587182220513424140562071551 rfl
  have hInt84 : (-9376963393446703652083865249623 : Int) * 1099511627776 ≤ (-936746628099 : Int) * 11006263566965255298565013504000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 974676384744741874424451432448 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P07AtanValue.hi))) = N3.frac (-936746628099) 1099511627776 := root129_rup_cert (-936746628099 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P07.g.lo = N3.frac (-936746628101) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-936746628101 : Int) * 1099511627776 = (-936746628101 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P07AtanValue.lo))) = q11EdgeS001G001082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P07.g.hi = N3.frac (-936746628099) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-936746628099 : Int) * 1099511627776 = (-936746628099 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P07AtanValue.hi))) = q11EdgeS001G001082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P07.l.lo = N3.frac (544368391045) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (544368391045 : Int) * 2199023255552 = (544368391045 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.lo) = q11EdgeS001G001082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P07.l.hi = N3.frac (544368391047) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (544368391047 : Int) * 2199023255552 = (544368391047 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P07LogValue.hi) = q11EdgeS001G001082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P07.a.lo = N3.frac (1664547683027) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1664547683027 : Int) * 1099511627776 = (1664547683027 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082P07AtanValue.lo = q11EdgeS001G001082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P07.a.hi = N3.frac (1664547683029) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1664547683029 : Int) * 1099511627776 = (1664547683029 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082P07AtanValue.hi = q11EdgeS001G001082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P07_exact : edge (q11EdgeS001G001082X - pinnedEdge 7) q11EdgeS001G001082Y = q11EdgeS001G001082P07 := by
  rw [q11EdgeS001G001082P07U_exact]
  exact q11EdgeS001G001082P07AtU_exact

end Li2Lean.P0.Q11Data
end
