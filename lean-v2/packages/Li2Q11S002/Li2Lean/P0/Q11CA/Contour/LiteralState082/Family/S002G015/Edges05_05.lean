/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G015.Coordinates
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
def q11EdgeS002G015082P05U : Rat := ((3814699636089632286277 : Rat) / 2513461143104143302500)
def q11EdgeS002G015082P05LogArgument : Rat := ((14728412264963467727278098337087242082520729 : Rat) / 6317486917894386737285735342455606506250000)
def q11EdgeS002G015082P05AtanArgument : Rat := ((3814699636089632286277 : Rat) / 420093979225000000000)
theorem q11EdgeS002G015082P05U_exact : q11EdgeS002G015082X - pinnedEdge 5 = q11EdgeS002G015082P05U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (28 : Int) * 5026922286208286605000) * (2513461143104143302500 : Int) = (3814699636089632286277 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 5) = N3.frac (3814699636089632286277) (2513461143104143302500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P05U = N3.frac (3814699636089632286277) (2513461143104143302500) := rfl
  have hInt9 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3814699636089632286277 : Int) * 2513461143104143302500 = (3814699636089632286277 : Int) * 2513461143104143302500 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 5) = q11EdgeS002G015082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P05LogArgument_exact : q11EdgeS002G015082P05U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P05LogArgument := by
  have hBridge1 : q11EdgeS002G015082P05U = N3.frac (3814699636089632286277) (2513461143104143302500) := rfl
  have hInt2 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3814699636089632286277 : Int) * (3814699636089632286277 : Int) * (6317486917894386737285735342455606506250000 : Int) = (14551933313582372995677473337087242082520729 : Int) * 2513461143104143302500 * 2513461143104143302500 := rfl
  have hBridge6 : (q11EdgeS002G015082P05U * q11EdgeS002G015082P05U) = N3.frac (14551933313582372995677473337087242082520729) (6317486917894386737285735342455606506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05U ^ 2) = (q11EdgeS002G015082P05U * q11EdgeS002G015082P05U) := pow_two q11EdgeS002G015082P05U
  have hBridge8 : (q11EdgeS002G015082P05U ^ 2) = N3.frac (14551933313582372995677473337087242082520729) (6317486917894386737285735342455606506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt10 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168037591690000000 : Int) * (168037591690000000 : Int) * (1010797906863101877965717654792897041 : Int) = (28236632220975157056100000000000000 : Int) * 1005384457241657321 * 1005384457241657321 := rfl
  have hBridge14 : (q11EdgeS002G015082Y * q11EdgeS002G015082Y) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G015082Y ^ 2) = (q11EdgeS002G015082Y * q11EdgeS002G015082Y) := pow_two q11EdgeS002G015082Y
  have hBridge16 : (q11EdgeS002G015082Y ^ 2) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := hBridge15.trans hBridge14
  have hInt17 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14551933313582372995677473337087242082520729 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 6317486917894386737285735342455606506250000) * (6317486917894386737285735342455606506250000 : Int) = (14728412264963467727278098337087242082520729 : Int) * 6317486917894386737285735342455606506250000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P05U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (14728412264963467727278098337087242082520729) (6317486917894386737285735342455606506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P05LogArgument = N3.frac (14728412264963467727278098337087242082520729) (6317486917894386737285735342455606506250000) := rfl
  have hInt23 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14728412264963467727278098337087242082520729 : Int) * 6317486917894386737285735342455606506250000 = (14728412264963467727278098337087242082520729 : Int) * 6317486917894386737285735342455606506250000 := rfl
  have hBridge26 : ((q11EdgeS002G015082P05U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P05AtanArgument_exact : q11EdgeS002G015082P05U / q11EdgeS002G015082Y = q11EdgeS002G015082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P05U = N3.frac (3814699636089632286277) (2513461143104143302500) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3814699636089632286277 : Int) * 1005384457241657321 * (420093979225000000000 : Int) = (3814699636089632286277 : Int) * 2513461143104143302500 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P05U / q11EdgeS002G015082Y) = N3.frac (3814699636089632286277) (420093979225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P05AtanArgument = N3.frac (3814699636089632286277) (420093979225000000000) := rfl
  have hInt10 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3814699636089632286277 : Int) * 420093979225000000000 = (3814699636089632286277 : Int) * 420093979225000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P05U / q11EdgeS002G015082Y) = q11EdgeS002G015082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P05LogK : Int := 1
def q11EdgeS002G015082P05LogDown : Rat := ((1281685324755 : Rat) / 1099511627776)
def q11EdgeS002G015082P05LogUp : Rat := ((320421331189 : Rat) / 274877906944)
def q11EdgeS002G015082P05LogY : Rat := ((182173696979 : Rat) / 2381196952531)
theorem q11EdgeS002G015082P05LogK_exact : logRed q11EdgeS002G015082P05LogArgument = q11EdgeS002G015082P05LogK := by
  have hBridge1 : q11EdgeS002G015082P05LogArgument = N3.frac (14728412264963467727278098337087242082520729) (6317486917894386737285735342455606506250000) := rfl
  have hInt2 : (6317486917894386737285735342455606506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2660027389703033466483079118643898982769369 : Int) * 14728412264963467727278098337087242082520729 + (-6201513440521520687005929490863990623120843 : Int) * 6317486917894386737285735342455606506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P05LogArgument.num = (14728412264963467727278098337087242082520729 : Int) ∧ q11EdgeS002G015082P05LogArgument.den = (6317486917894386737285735342455606506250000 : Nat) := N3.canonical hInt2 (2660027389703033466483079118643898982769369) (-6201513440521520687005929490863990623120843) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14728412264963467727278098337087242082520729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14728412264963467727278098337087242082520729 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14728412264963467727278098337087242082520729 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6317486917894386737285735342455606506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6317486917894386737285735342455606506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6317486917894386737285735342455606506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12634973835788773474571470684911213012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14728412264963467727278098337087242082520729 : Int) * 1 * (12634973835788773474571470684911213012500000 : Int) = (14728412264963467727278098337087242082520729 : Int) * 6317486917894386737285735342455606506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P05LogArgument / pow2z (1 : Int)) = N3.frac (14728412264963467727278098337087242082520729) (12634973835788773474571470684911213012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12634973835788773474571470684911213012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12634973835788773474571470684911213012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14728412264963467727278098337087242082520729 : Int) * 3 ≤ (4 : Int) * 12634973835788773474571470684911213012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6354658548264690716451587728383125802437813 rfl
  have hBridge42 : (q11EdgeS002G015082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12634973835788773474571470684911213012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12634973835788773474571470684911213012499999 rfl
  have hInt45 : (2 : Int) * 12634973835788773474571470684911213012500000 ≤ (14728412264963467727278098337087242082520729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18915289123312856232691353641439300222562187 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G015082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14728412264963467727278098337087242082520729 : Int) - (Nat.log2 6317486917894386737285735342455606506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G015082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G015082P05LogDown_exact : rdn (q11EdgeS002G015082P05LogArgument / pow2z q11EdgeS002G015082P05LogK) = q11EdgeS002G015082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogArgument = N3.frac (14728412264963467727278098337087242082520729) (6317486917894386737285735342455606506250000) := rfl
  have hInt10 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12634973835788773474571470684911213012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14728412264963467727278098337087242082520729 : Int) * 1 * (12634973835788773474571470684911213012500000 : Int) = (14728412264963467727278098337087242082520729 : Int) * 6317486917894386737285735342455606506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P05LogArgument / pow2z q11EdgeS002G015082P05LogK) = N3.frac (14728412264963467727278098337087242082520729) (12634973835788773474571470684911213012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12634973835788773474571470684911213012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1281685324755 : Int) * 12634973835788773474571470684911213012500000 ≤ (14728412264963467727278098337087242082520729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12123241653920001196201964407890485614668704 rfl
  have hInt18 : (14728412264963467727278098337087242082520729 : Int) * 1099511627776 < ((1281685324755 : Int)+1) * 12634973835788773474571470684911213012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511732181868772278369506277020727397831295 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P05LogArgument / pow2z q11EdgeS002G015082P05LogK)) = N3.frac (1281685324755) 1099511627776 := root129_rdn_cert (1281685324755 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P05LogDown = N3.frac (1281685324755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281685324755 : Int) * 1099511627776 = (1281685324755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P05LogArgument / pow2z q11EdgeS002G015082P05LogK)) = q11EdgeS002G015082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P05LogUp_exact : rup (q11EdgeS002G015082P05LogArgument / pow2z q11EdgeS002G015082P05LogK) = q11EdgeS002G015082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G015082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogArgument = N3.frac (14728412264963467727278098337087242082520729) (6317486917894386737285735342455606506250000) := rfl
  have hInt10 : (6317486917894386737285735342455606506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12634973835788773474571470684911213012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14728412264963467727278098337087242082520729 : Int) * 1 * (12634973835788773474571470684911213012500000 : Int) = (14728412264963467727278098337087242082520729 : Int) * 6317486917894386737285735342455606506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P05LogArgument / pow2z q11EdgeS002G015082P05LogK) = N3.frac (14728412264963467727278098337087242082520729) (12634973835788773474571470684911213012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12634973835788773474571470684911213012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1281685324756 : Int)-1) * 12634973835788773474571470684911213012500000 < (14728412264963467727278098337087242082520729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12123241653920001196201964407890485614668703 rfl
  have hInt18 : (14728412264963467727278098337087242082520729 : Int) * 1099511627776 ≤ (1281685324756 : Int) * 12634973835788773474571470684911213012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511732181868772278369506277020727397831296 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P05LogArgument / pow2z q11EdgeS002G015082P05LogK)) = N3.frac (1281685324756) 1099511627776 := root129_rup_cert (1281685324756 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P05LogUp = N3.frac (320421331189) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1281685324756 : Int) * 274877906944 = (320421331189 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P05LogArgument / pow2z q11EdgeS002G015082P05LogK)) = q11EdgeS002G015082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P05LogY_exact : logCoordinate q11EdgeS002G015082P05LogDown = q11EdgeS002G015082P05LogY := by
  have hBridge1 : q11EdgeS002G015082P05LogDown = N3.frac (1281685324755) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1281685324755 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (182173696979 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P05LogDown - (1 : Rat)) = N3.frac (182173696979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1281685324755 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2381196952531 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P05LogDown + (1 : Rat)) = N3.frac (2381196952531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182173696979 : Int) * 1099511627776 * (2381196952531 : Int) = (182173696979 : Int) * 1099511627776 * (2381196952531 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P05LogDown - (1 : Rat)) / (q11EdgeS002G015082P05LogDown + (1 : Rat))) = N3.frac (182173696979) (2381196952531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P05LogDown = ((q11EdgeS002G015082P05LogDown - (1 : Rat)) / (q11EdgeS002G015082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P05LogDown = N3.frac (182173696979) (2381196952531) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt23 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (182173696979 : Int) * 2381196952531 = (182173696979 : Int) * 2381196952531 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P05LogDown = q11EdgeS002G015082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P05LogH0 : Rat := ((20347257873741615443699390957582719980315629806959973173521718447150484929033502872805572914236938129160885335670988604774390988 : Rat) / 20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465)
def q11EdgeS002G015082P05LogH1 : Rat := ((1198045750427859849964932162303148339720176328744153587206405955361590940776187787109532000429331003203 : Rat) / 3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065)
def q11EdgeS002G015082P05LogH2 : Rat := ((126860172886128890729267076311439690903716707130853036549180044741008197778528 : Rat) / 631648031983927722009945903760073243668739455433494125586513960638991582729665)
def q11EdgeS002G015082P05LogH3 : Rat := ((3197411026725030685050544605838139902772351527726559 : Rat) / 22279965134462502323679677869646811156763067990530053)
def q11EdgeS002G015082P05LogH4 : Rat := ((62669773497011104763903540 : Rat) / 561339793747549225263290139)
def q11EdgeS002G015082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P05LogP1 : Rat := ((33187255870996513726441 : Rat) / 5670098926742921467305961)
def q11EdgeS002G015082P05LogP2 : Rat := ((1101393952246992568935722342524325328182526481 : Rat) / 32150021839051229904299679465579814079023186133521)
def q11EdgeS002G015082P05LogP3 : Rat := ((36552242907989058014891662334735938614466245619474263211403472384121 : Rat) / 182293804324365864937935325760482898605696812534918939563207492247905218681)
def q11EdgeS002G015082P05LogP4 : Rat := ((1213068638046250547290500658724596212186993369356186612929048030330391102071337452266243361 : Rat) / 1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441)
def q11EdgeS002G015082P05LogP5 : Rat := ((40258419279922173355985558344085114863468773804566676591553858956781533864251972251011787063570420202142286408201 : Rat) / 5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801)
def q11EdgeS002G015082P05LogP6 : Rat := ((1336066461604636388268848765653402979629922591110782455242867062038100256539576140325469611169506973971246537569846891709810283772942641 : Rat) / 33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761)
theorem q11EdgeS002G015082P05LogH6_exact : hsum (q11EdgeS002G015082P05LogY ^ 2) 6 0 = q11EdgeS002G015082P05LogH6 := by
  have hBridge1 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt2 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge6 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge8 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P05LogH5_exact : hsum (q11EdgeS002G015082P05LogY ^ 2) 5 1 = q11EdgeS002G015082P05LogH5 := by
  have hBridge1 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt2 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge6 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge8 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187255870996513726441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5670098926742921467305961 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH6)) = q11EdgeS002G015082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 5 0 q11EdgeS002G015082P05LogH6 q11EdgeS002G015082P05LogH5 q11EdgeS002G015082P05LogH6_exact hBridge32
theorem q11EdgeS002G015082P05LogH4_exact : hsum (q11EdgeS002G015082P05LogY ^ 2) 4 2 = q11EdgeS002G015082P05LogH4 := by
  have hBridge1 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt2 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge6 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge8 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogH4 = N3.frac (62669773497011104763903540) (561339793747549225263290139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62371088194172136140365571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187255870996513726441 : Int) * (1 : Int) * (62371088194172136140365571 : Int) = (33187255870996513726441 : Int) * 5670098926742921467305961 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH5) = N3.frac (33187255870996513726441) (62371088194172136140365571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62371088194172136140365571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (561339793747549225263290139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62371088194172136140365571 + (33187255870996513726441 : Int) * 9) * (561339793747549225263290139 : Int) = (62669773497011104763903540 : Int) * 9 * 62371088194172136140365571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH5)) = N3.frac (62669773497011104763903540) (561339793747549225263290139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (561339793747549225263290139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (561339793747549225263290139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62669773497011104763903540 : Int) * 561339793747549225263290139 = (62669773497011104763903540 : Int) * 561339793747549225263290139 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH5)) = q11EdgeS002G015082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 4 1 q11EdgeS002G015082P05LogH5 q11EdgeS002G015082P05LogH4 q11EdgeS002G015082P05LogH5_exact hBridge32
theorem q11EdgeS002G015082P05LogH3_exact : hsum (q11EdgeS002G015082P05LogY ^ 2) 3 3 = q11EdgeS002G015082P05LogH3 := by
  have hBridge1 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt2 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge6 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge8 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogH3 = N3.frac (3197411026725030685050544605838139902772351527726559) (22279965134462502323679677869646811156763067990530053) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P05LogH4 = N3.frac (62669773497011104763903540) (561339793747549225263290139) := rfl
  have hInt19 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (561339793747549225263290139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3182852162066071760525668267092401593823295427218579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187255870996513726441 : Int) * (62669773497011104763903540 : Int) * (3182852162066071760525668267092401593823295427218579 : Int) = (2079837808422703503553762677962615564150871501140 : Int) * 5670098926742921467305961 * 561339793747549225263290139 := rfl
  have hBridge23 : ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH4) = N3.frac (2079837808422703503553762677962615564150871501140) (3182852162066071760525668267092401593823295427218579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3182852162066071760525668267092401593823295427218579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22279965134462502323679677869646811156763067990530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3182852162066071760525668267092401593823295427218579 + (2079837808422703503553762677962615564150871501140 : Int) * 7) * (22279965134462502323679677869646811156763067990530053 : Int) = (3197411026725030685050544605838139902772351527726559 : Int) * 7 * 3182852162066071760525668267092401593823295427218579 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH4)) = N3.frac (3197411026725030685050544605838139902772351527726559) (22279965134462502323679677869646811156763067990530053) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22279965134462502323679677869646811156763067990530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22279965134462502323679677869646811156763067990530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3197411026725030685050544605838139902772351527726559 : Int) * 22279965134462502323679677869646811156763067990530053 = (3197411026725030685050544605838139902772351527726559 : Int) * 22279965134462502323679677869646811156763067990530053 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH4)) = q11EdgeS002G015082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 3 2 q11EdgeS002G015082P05LogH4 q11EdgeS002G015082P05LogH3 q11EdgeS002G015082P05LogH4_exact hBridge32
theorem q11EdgeS002G015082P05LogH2_exact : hsum (q11EdgeS002G015082P05LogY ^ 2) 2 4 = q11EdgeS002G015082P05LogH2 := by
  have hBridge1 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt2 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge6 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge8 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogH2 = N3.frac (126860172886128890729267076311439690903716707130853036549180044741008197778528) (631648031983927722009945903760073243668739455433494125586513960638991582729665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P05LogH3 = N3.frac (3197411026725030685050544605838139902772351527726559) (22279965134462502323679677869646811156763067990530053) := rfl
  have hInt19 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22279965134462502323679677869646811156763067990530053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126329606396785544401989180752014648733747891086698825117302792127798316545933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187255870996513726441 : Int) * (3197411026725030685050544605838139902772351527726559 : Int) * (126329606396785544401989180752014648733747891086698825117302792127798316545933 : Int) = (106113297868669265455579111885008433993763208830842286375450522641976246519 : Int) * 5670098926742921467305961 * 22279965134462502323679677869646811156763067990530053 := rfl
  have hBridge23 : ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH3) = N3.frac (106113297868669265455579111885008433993763208830842286375450522641976246519) (126329606396785544401989180752014648733747891086698825117302792127798316545933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126329606396785544401989180752014648733747891086698825117302792127798316545933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (631648031983927722009945903760073243668739455433494125586513960638991582729665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126329606396785544401989180752014648733747891086698825117302792127798316545933 + (106113297868669265455579111885008433993763208830842286375450522641976246519 : Int) * 5) * (631648031983927722009945903760073243668739455433494125586513960638991582729665 : Int) = (126860172886128890729267076311439690903716707130853036549180044741008197778528 : Int) * 5 * 126329606396785544401989180752014648733747891086698825117302792127798316545933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH3)) = N3.frac (126860172886128890729267076311439690903716707130853036549180044741008197778528) (631648031983927722009945903760073243668739455433494125586513960638991582729665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (631648031983927722009945903760073243668739455433494125586513960638991582729665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (631648031983927722009945903760073243668739455433494125586513960638991582729665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126860172886128890729267076311439690903716707130853036549180044741008197778528 : Int) * 631648031983927722009945903760073243668739455433494125586513960638991582729665 = (126860172886128890729267076311439690903716707130853036549180044741008197778528 : Int) * 631648031983927722009945903760073243668739455433494125586513960638991582729665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH3)) = q11EdgeS002G015082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 2 3 q11EdgeS002G015082P05LogH3 q11EdgeS002G015082P05LogH2 q11EdgeS002G015082P05LogH3_exact hBridge32
theorem q11EdgeS002G015082P05LogH1_exact : hsum (q11EdgeS002G015082P05LogY ^ 2) 1 5 = q11EdgeS002G015082P05LogH1 := by
  have hBridge1 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt2 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge6 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge8 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogH1 = N3.frac (1198045750427859849964932162303148339720176328744153587206405955361590940776187787109532000429331003203) (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P05LogH2 = N3.frac (126860172886128890729267076311439690903716707130853036549180044741008197778528) (631648031983927722009945903760073243668739455433494125586513960638991582729665) := rfl
  have hInt19 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (631648031983927722009945903760073243668739455433494125586513960638991582729665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187255870996513726441 : Int) * (126860172886128890729267076311439690903716707130853036549180044741008197778528 : Int) * (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 : Int) = (4210141017410813774051163169974216462371203777005569242084056180372630719191471511854970475295658848 : Int) * 5670098926742921467305961 * 631648031983927722009945903760073243668739455433494125586513960638991582729665 := rfl
  have hBridge23 : ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH2) = N3.frac (4210141017410813774051163169974216462371203777005569242084056180372630719191471511854970475295658848) (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 + (4210141017410813774051163169974216462371203777005569242084056180372630719191471511854970475295658848 : Int) * 3) * (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 : Int) = (1198045750427859849964932162303148339720176328744153587206405955361590940776187787109532000429331003203 : Int) * 3 * 3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH2)) = N3.frac (1198045750427859849964932162303148339720176328744153587206405955361590940776187787109532000429331003203) (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1198045750427859849964932162303148339720176328744153587206405955361590940776187787109532000429331003203 : Int) * 3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 = (1198045750427859849964932162303148339720176328744153587206405955361590940776187787109532000429331003203 : Int) * 3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH2)) = q11EdgeS002G015082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 1 4 q11EdgeS002G015082P05LogH2 q11EdgeS002G015082P05LogH1 q11EdgeS002G015082P05LogH2_exact hBridge32
theorem q11EdgeS002G015082P05LogH0_exact : hsum (q11EdgeS002G015082P05LogY ^ 2) 0 6 = q11EdgeS002G015082P05LogH0 := by
  have hBridge1 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt2 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge6 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge8 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P05LogH0 = N3.frac (20347257873741615443699390957582719980315629806959973173521718447150484929033502872805572914236938129160885335670988604774390988) (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P05LogH1 = N3.frac (1198045750427859849964932162303148339720176328744153587206405955361590940776187787109532000429331003203) (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065) := rfl
  have hInt19 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33187255870996513726441 : Int) * (1198045750427859849964932162303148339720176328744153587206405955361590940776187787109532000429331003203 : Int) * (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 : Int) = (39759850864609415852491685086779994169087658200670415993747788096556410183417354185968312042891671174201120401488474436790523 : Int) * 5670098926742921467305961 * 3581506828231347108572642997399522369773415374901444053892965697543654930170988946793031089862106033065 := rfl
  have hBridge23 : ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH1) = N3.frac (39759850864609415852491685086779994169087658200670415993747788096556410183417354185968312042891671174201120401488474436790523) (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 + (39759850864609415852491685086779994169087658200670415993747788096556410183417354185968312042891671174201120401488474436790523 : Int) * 1) * (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 : Int) = (20347257873741615443699390957582719980315629806959973173521718447150484929033502872805572914236938129160885335670988604774390988 : Int) * 1 * 20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH1)) = N3.frac (20347257873741615443699390957582719980315629806959973173521718447150484929033502872805572914236938129160885335670988604774390988) (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20347257873741615443699390957582719980315629806959973173521718447150484929033502872805572914236938129160885335670988604774390988 : Int) * 20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 = (20347257873741615443699390957582719980315629806959973173521718447150484929033502872805572914236938129160885335670988604774390988 : Int) * 20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P05LogY ^ 2) * q11EdgeS002G015082P05LogH1)) = q11EdgeS002G015082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 0 5 q11EdgeS002G015082P05LogH1 q11EdgeS002G015082P05LogH0 q11EdgeS002G015082P05LogH1_exact hBridge32
theorem q11EdgeS002G015082P05LogP0_exact : (q11EdgeS002G015082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P05LogP0 := by
  have hBridge1 : q11EdgeS002G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P05LogP1_exact : (q11EdgeS002G015082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P05LogP1 := by
  have hBridge1 : q11EdgeS002G015082P05LogP1 = N3.frac (33187255870996513726441) (5670098926742921467305961) := rfl
  have hBridge2 : q11EdgeS002G015082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt4 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge8 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge10 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33187255870996513726441 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 1 * 5670098926742921467305961 := rfl
  have hBridge15 : (q11EdgeS002G015082P05LogP0 * (q11EdgeS002G015082P05LogY ^ 2)) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33187255870996513726441 : Int) * 5670098926742921467305961 = (33187255870996513726441 : Int) * 5670098926742921467305961 := rfl
  have hBridge19 : (q11EdgeS002G015082P05LogP0 * (q11EdgeS002G015082P05LogY ^ 2)) = q11EdgeS002G015082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 0 q11EdgeS002G015082P05LogP0 q11EdgeS002G015082P05LogP1 q11EdgeS002G015082P05LogP0_exact hBridge19
theorem q11EdgeS002G015082P05LogP2_exact : (q11EdgeS002G015082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P05LogP2 := by
  have hBridge1 : q11EdgeS002G015082P05LogP2 = N3.frac (1101393952246992568935722342524325328182526481) (32150021839051229904299679465579814079023186133521) := rfl
  have hBridge2 : q11EdgeS002G015082P05LogP1 = N3.frac (33187255870996513726441) (5670098926742921467305961) := rfl
  have hBridge3 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt4 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge8 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge10 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge9.trans hBridge8
  have hInt11 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32150021839051229904299679465579814079023186133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33187255870996513726441 : Int) * (33187255870996513726441 : Int) * (32150021839051229904299679465579814079023186133521 : Int) = (1101393952246992568935722342524325328182526481 : Int) * 5670098926742921467305961 * 5670098926742921467305961 := rfl
  have hBridge15 : (q11EdgeS002G015082P05LogP1 * (q11EdgeS002G015082P05LogY ^ 2)) = N3.frac (1101393952246992568935722342524325328182526481) (32150021839051229904299679465579814079023186133521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32150021839051229904299679465579814079023186133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32150021839051229904299679465579814079023186133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1101393952246992568935722342524325328182526481 : Int) * 32150021839051229904299679465579814079023186133521 = (1101393952246992568935722342524325328182526481 : Int) * 32150021839051229904299679465579814079023186133521 := rfl
  have hBridge19 : (q11EdgeS002G015082P05LogP1 * (q11EdgeS002G015082P05LogY ^ 2)) = q11EdgeS002G015082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 1 q11EdgeS002G015082P05LogP1 q11EdgeS002G015082P05LogP2 q11EdgeS002G015082P05LogP1_exact hBridge19
theorem q11EdgeS002G015082P05LogP3_exact : (q11EdgeS002G015082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P05LogP3 := by
  have hBridge1 : q11EdgeS002G015082P05LogP3 = N3.frac (36552242907989058014891662334735938614466245619474263211403472384121) (182293804324365864937935325760482898605696812534918939563207492247905218681) := rfl
  have hBridge2 : q11EdgeS002G015082P05LogP2 = N3.frac (1101393952246992568935722342524325328182526481) (32150021839051229904299679465579814079023186133521) := rfl
  have hBridge3 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt4 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge8 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge10 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge9.trans hBridge8
  have hInt11 : (32150021839051229904299679465579814079023186133521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182293804324365864937935325760482898605696812534918939563207492247905218681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1101393952246992568935722342524325328182526481 : Int) * (33187255870996513726441 : Int) * (182293804324365864937935325760482898605696812534918939563207492247905218681 : Int) = (36552242907989058014891662334735938614466245619474263211403472384121 : Int) * 32150021839051229904299679465579814079023186133521 * 5670098926742921467305961 := rfl
  have hBridge15 : (q11EdgeS002G015082P05LogP2 * (q11EdgeS002G015082P05LogY ^ 2)) = N3.frac (36552242907989058014891662334735938614466245619474263211403472384121) (182293804324365864937935325760482898605696812534918939563207492247905218681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182293804324365864937935325760482898605696812534918939563207492247905218681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182293804324365864937935325760482898605696812534918939563207492247905218681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36552242907989058014891662334735938614466245619474263211403472384121 : Int) * 182293804324365864937935325760482898605696812534918939563207492247905218681 = (36552242907989058014891662334735938614466245619474263211403472384121 : Int) * 182293804324365864937935325760482898605696812534918939563207492247905218681 := rfl
  have hBridge19 : (q11EdgeS002G015082P05LogP2 * (q11EdgeS002G015082P05LogY ^ 2)) = q11EdgeS002G015082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 2 q11EdgeS002G015082P05LogP2 q11EdgeS002G015082P05LogP3 q11EdgeS002G015082P05LogP2_exact hBridge19
theorem q11EdgeS002G015082P05LogP4_exact : (q11EdgeS002G015082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P05LogP4 := by
  have hBridge1 : q11EdgeS002G015082P05LogP4 = N3.frac (1213068638046250547290500658724596212186993369356186612929048030330391102071337452266243361) (1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441) := rfl
  have hBridge2 : q11EdgeS002G015082P05LogP3 = N3.frac (36552242907989058014891662334735938614466245619474263211403472384121) (182293804324365864937935325760482898605696812534918939563207492247905218681) := rfl
  have hBridge3 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt4 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge8 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge10 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge9.trans hBridge8
  have hInt11 : (182293804324365864937935325760482898605696812534918939563207492247905218681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36552242907989058014891662334735938614466245619474263211403472384121 : Int) * (33187255870996513726441 : Int) * (1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441 : Int) = (1213068638046250547290500658724596212186993369356186612929048030330391102071337452266243361 : Int) * 182293804324365864937935325760482898605696812534918939563207492247905218681 * 5670098926742921467305961 := rfl
  have hBridge15 : (q11EdgeS002G015082P05LogP3 * (q11EdgeS002G015082P05LogY ^ 2)) = N3.frac (1213068638046250547290500658724596212186993369356186612929048030330391102071337452266243361) (1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1213068638046250547290500658724596212186993369356186612929048030330391102071337452266243361 : Int) * 1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441 = (1213068638046250547290500658724596212186993369356186612929048030330391102071337452266243361 : Int) * 1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441 := rfl
  have hBridge19 : (q11EdgeS002G015082P05LogP3 * (q11EdgeS002G015082P05LogY ^ 2)) = q11EdgeS002G015082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 3 q11EdgeS002G015082P05LogP3 q11EdgeS002G015082P05LogP4 q11EdgeS002G015082P05LogP3_exact hBridge19
theorem q11EdgeS002G015082P05LogP5_exact : (q11EdgeS002G015082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P05LogP5 := by
  have hBridge1 : q11EdgeS002G015082P05LogP5 = N3.frac (40258419279922173355985558344085114863468773804566676591553858956781533864251972251011787063570420202142286408201) (5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801) := rfl
  have hBridge2 : q11EdgeS002G015082P05LogP4 = N3.frac (1213068638046250547290500658724596212186993369356186612929048030330391102071337452266243361) (1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441) := rfl
  have hBridge3 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt4 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge8 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge10 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge9.trans hBridge8
  have hInt11 : (1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213068638046250547290500658724596212186993369356186612929048030330391102071337452266243361 : Int) * (33187255870996513726441 : Int) * (5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801 : Int) = (40258419279922173355985558344085114863468773804566676591553858956781533864251972251011787063570420202142286408201 : Int) * 1033623904251471027005091774141276297192904870101426855380365280676379489226836636881105653639857441 * 5670098926742921467305961 := rfl
  have hBridge15 : (q11EdgeS002G015082P05LogP4 * (q11EdgeS002G015082P05LogY ^ 2)) = N3.frac (40258419279922173355985558344085114863468773804566676591553858956781533864251972251011787063570420202142286408201) (5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40258419279922173355985558344085114863468773804566676591553858956781533864251972251011787063570420202142286408201 : Int) * 5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801 = (40258419279922173355985558344085114863468773804566676591553858956781533864251972251011787063570420202142286408201 : Int) * 5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801 := rfl
  have hBridge19 : (q11EdgeS002G015082P05LogP4 * (q11EdgeS002G015082P05LogY ^ 2)) = q11EdgeS002G015082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 4 q11EdgeS002G015082P05LogP4 q11EdgeS002G015082P05LogP5 q11EdgeS002G015082P05LogP4_exact hBridge19
theorem q11EdgeS002G015082P05LogP6_exact : (q11EdgeS002G015082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P05LogP6 := by
  have hBridge1 : q11EdgeS002G015082P05LogP6 = N3.frac (1336066461604636388268848765653402979629922591110782455242867062038100256539576140325469611169506973971246537569846891709810283772942641) (33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761) := rfl
  have hBridge2 : q11EdgeS002G015082P05LogP5 = N3.frac (40258419279922173355985558344085114863468773804566676591553858956781533864251972251011787063570420202142286408201) (5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801) := rfl
  have hBridge3 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hInt4 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge8 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge10 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge9.trans hBridge8
  have hInt11 : (5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40258419279922173355985558344085114863468773804566676591553858956781533864251972251011787063570420202142286408201 : Int) * (33187255870996513726441 : Int) * (33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761 : Int) = (1336066461604636388268848765653402979629922591110782455242867062038100256539576140325469611169506973971246537569846891709810283772942641 : Int) * 5860749790152094091730706860749189029190921255053189829012401344604308374848509529183147071340273148048105112631890369505801 * 5670098926742921467305961 := rfl
  have hBridge15 : (q11EdgeS002G015082P05LogP5 * (q11EdgeS002G015082P05LogY ^ 2)) = N3.frac (1336066461604636388268848765653402979629922591110782455242867062038100256539576140325469611169506973971246537569846891709810283772942641) (33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1336066461604636388268848765653402979629922591110782455242867062038100256539576140325469611169506973971246537569846891709810283772942641 : Int) * 33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761 = (1336066461604636388268848765653402979629922591110782455242867062038100256539576140325469611169506973971246537569846891709810283772942641 : Int) * 33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761 := rfl
  have hBridge19 : (q11EdgeS002G015082P05LogP5 * (q11EdgeS002G015082P05LogY ^ 2)) = q11EdgeS002G015082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05LogY ^ 2) 5 q11EdgeS002G015082P05LogP5 q11EdgeS002G015082P05LogP6 q11EdgeS002G015082P05LogP5_exact hBridge19
def q11EdgeS002G015082P05LogPositive : QI := ⟨((232672313621 : Rat) / 274877906944), ((465344627243 : Rat) / 549755813888)⟩
theorem q11EdgeS002G015082P05LogPositive_exact : logPos q11EdgeS002G015082P05LogArgument q11EdgeS002G015082P05LogK = q11EdgeS002G015082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P05LogArgument q11EdgeS002G015082P05LogK q11EdgeS002G015082P05LogDown q11EdgeS002G015082P05LogUp q11EdgeS002G015082P05LogY q11EdgeS002G015082P05LogH0 q11EdgeS002G015082P05LogP6 q11EdgeS002G015082P05LogPositive
    q11EdgeS002G015082P05LogDown_exact q11EdgeS002G015082P05LogUp_exact q11EdgeS002G015082P05LogY_exact q11EdgeS002G015082P05LogH0_exact q11EdgeS002G015082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P05LogDown = N3.frac (1281685324755) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P05LogUp = N3.frac (320421331189) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G015082P05LogY = N3.frac (182173696979) (2381196952531) := rfl
  have hBridge7 : q11EdgeS002G015082P05LogH0 = N3.frac (20347257873741615443699390957582719980315629806959973173521718447150484929033502872805572914236938129160885335670988604774390988) (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465) := rfl
  have hBridge8 : q11EdgeS002G015082P05LogP6 = N3.frac (1336066461604636388268848765653402979629922591110782455242867062038100256539576140325469611169506973971246537569846891709810283772942641) (33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1281685324755 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281685324754 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2381196952531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2381196952530 rfl
  have hInt15 : (0 : Int) * 2381196952531 ≤ (182173696979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182173696979 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G015082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182173696979 : Int) * (20347257873741615443699390957582719980315629806959973173521718447150484929033502872805572914236938129160885335670988604774390988 : Int) * (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 : Int) = (3706735190244576892782439483073527072020628389230666418095114522666546867474655671689408419660689921750526288679891377727531896507180425252 : Int) * 2381196952531 * 20307498022877006027846899272495939986146542148759302757527970659053928518850085518619604602194046457986684215269500130337600465 := rfl
  have hBridge21 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0) = N3.frac (3706735190244576892782439483073527072020628389230666418095114522666546867474655671689408419660689921750526288679891377727531896507180425252) (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3706735190244576892782439483073527072020628389230666418095114522666546867474655671689408419660689921750526288679891377727531896507180425252 : Int) * (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 : Int) = (7413470380489153785564878966147054144041256778461332836190229045333093734949311343378816839321379843501052577359782755455063793014360850504 : Int) * 1 * 48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) = N3.frac (7413470380489153785564878966147054144041256778461332836190229045333093734949311343378816839321379843501052577359782755455063793014360850504) (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79129629972996414416684444469027792351761660756037357512927883574793271728677174270462464746783537761306970853442377003400654247423589997260517917808770751125091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182173696979 : Int) * (1336066461604636388268848765653402979629922591110782455242867062038100256539576140325469611169506973971246537569846891709810283772942641 : Int) * (79129629972996414416684444469027792351761660756037357512927883574793271728677174270462464746783537761306970853442377003400654247423589997260517917808770751125091 : Int) = (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539 : Int) * 2381196952531 * 33231031095050190919786123214650142440121196291676171388803220913638546192602007934281447263367775915269474039892138366981215913532113553274431379761 := rfl
  have hBridge31 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) = N3.frac (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539) (79129629972996414416684444469027792351761660756037357512927883574793271728677174270462464746783537761306970853442377003400654247423589997260517917808770751125091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2381196952531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (182173696979 : Int) * (182173696979 : Int) * (5670098926742921467305961 : Int) = (33187255870996513726441 : Int) * 2381196952531 * 2381196952531 := rfl
  have hBridge36 : (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) = N3.frac (33187255870996513726441) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G015082P05LogY ^ 2) = (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogY) := pow_two q11EdgeS002G015082P05LogY
  have hBridge38 : (q11EdgeS002G015082P05LogY ^ 2) = N3.frac (33187255870996513726441) (5670098926742921467305961) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5670098926742921467305961 - (33187255870996513726441 : Int) * 1) * (5670098926742921467305961 : Int) = (5636911670871924953579520 : Int) * 1 * 5670098926742921467305961 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2)) = N3.frac (5636911670871924953579520) (5670098926742921467305961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (79129629972996414416684444469027792351761660756037357512927883574793271728677174270462464746783537761306970853442377003400654247423589997260517917808770751125091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5670098926742921467305961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (78666481920234023454594691077409270437197172034956672475081156546753154517391869302751083627687781360969896144171524658713202286301287377892679151920723651461120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5636911670871924953579520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539 : Int) * 5670098926742921467305961 * (78666481920234023454594691077409270437197172034956672475081156546753154517391869302751083627687781360969896144171524658713202286301287377892679151920723651461120 : Int) = (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539 : Int) * 79129629972996414416684444469027792351761660756037357512927883574793271728677174270462464746783537761306970853442377003400654247423589997260517917808770751125091 * (5636911670871924953579520 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))) = N3.frac (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539) (78666481920234023454594691077409270437197172034956672475081156546753154517391869302751083627687781360969896144171524658713202286301287377892679151920723651461120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (78666481920234023454594691077409270437197172034956672475081156546753154517391869302751083627687781360969896144171524658713202286301287377892679151920723651461120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539 : Int) * (39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560 : Int) = (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539 : Int) * 1 * 78666481920234023454594691077409270437197172034956672475081156546753154517391869302751083627687781360969896144171524658713202286301287377892679151920723651461120 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2)))) = N3.frac (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539) (39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G015082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G015082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G015082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G015082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((320421331189 : Int) * 1099511627776 - (1281685324755 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G015082P05LogUp - q11EdgeS002G015082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1281685324755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1281685324755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1281685324755 : Int) = (1 : Int) * 1099511627776 * (1281685324755 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G015082P05LogUp - q11EdgeS002G015082P05LogDown) / q11EdgeS002G015082P05LogDown) = N3.frac (1) (1281685324755) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7413470380489153785564878966147054144041256778461332836190229045333093734949311343378816839321379843501052577359782755455063793014360850504 : Int) * 39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560 - (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539 : Int) * 48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915) * (825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760 : Int) = (126633568816487740497609469424765476083049341921309746124432533699750010062970965248563768485315424009150971954289418462329161252357599749375863901931891818981857 : Int) * 48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 * 39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) = N3.frac (126633568816487740497609469424765476083049341921309746124432533699750010062970965248563768485315424009150971954289418462329161252357599749375863901931891818981857) (825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G015082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((126633568816487740497609469424765476083049341921309746124432533699750010062970965248563768485315424009150971954289418462329161252357599749375863901931891818981857 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760) * (78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 : Int) = (66678218399627596092031778258388869777797972319147051751673161204130134842509326262191078512886738109653612606121097988365949864751829431858508131214421175379433928145622489617 : Int) * 825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) + ((q11EdgeS002G015082P05LogK : Rat) * L2.lo)) = N3.frac (66678218399627596092031778258388869777797972319147051751673161204130134842509326262191078512886738109653612606121097988365949864751829431858508131214421175379433928145622489617) (78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (165199612032491449254648851262559467918114061273409012197670428748181624486522925535777275618144340858036781902760201783297724801232703493574626219033519668068352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7413470380489153785564878966147054144041256778461332836190229045333093734949311343378816839321379843501052577359782755455063793014360850504 : Int) * 39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560 + (243396166720167767497966245419321217351277227674242202021003694010908870287662906908750483381066717281065106994152226697768005837630053520681981539 : Int) * 48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915) * (165199612032491449254648851262559467918114061273409012197670428748181624486522925535777275618144340858036781902760201783297724801232703493574626219033519668068352 : Int) = (25326713763299592627322343294200078133071390682487699953598970374446978443623884684223170065481118305890595351283044639364583129175781201124208872835952092441299 : Int) * 48356152405604034474542353871105053241082412522608996188861988552331998212669334225385737136576645982069327179177174887231601527461048526915 * 39333240960117011727297345538704635218598586017478336237540578273376577258695934651375541813843890680484948072085762329356601143150643688946339575960361825730560 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) = N3.frac (25326713763299592627322343294200078133071390682487699953598970374446978443623884684223170065481118305890595351283044639364583129175781201124208872835952092441299) (165199612032491449254648851262559467918114061273409012197670428748181624486522925535777275618144340858036781902760201783297724801232703493574626219033519668068352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (165199612032491449254648851262559467918114061273409012197670428748181624486522925535777275618144340858036781902760201783297724801232703493574626219033519668068352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1281685324755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((25326713763299592627322343294200078133071390682487699953598970374446978443623884684223170065481118305890595351283044639364583129175781201124208872835952092441299 : Int) * 1281685324755 + (1 : Int) * 165199612032491449254648851262559467918114061273409012197670428748181624486522925535777275618144340858036781902760201783297724801232703493574626219033519668068352) * (825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760 : Int) = (126633568817142425583211353199844231687629357436450641197678475433471219798170172913425944658317010437338201498862878179073318239485755065424269884546597293692447 : Int) * 165199612032491449254648851262559467918114061273409012197670428748181624486522925535777275618144340858036781902760201783297724801232703493574626219033519668068352 * 1281685324755 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) + ((q11EdgeS002G015082P05LogUp - q11EdgeS002G015082P05LogDown) / q11EdgeS002G015082P05LogDown)) = N3.frac (126633568817142425583211353199844231687629357436450641197678475433471219798170172913425944658317010437338201498862878179073318239485755065424269884546597293692447) (825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G015082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((126633568817142425583211353199844231687629357436450641197678475433471219798170172913425944658317010437338201498862878179073318239485755065424269884546597293692447 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760) * (78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 : Int) = (66678218399690031727257825949280251313409435844104107073637092482367311241376700664104061863205093770651586613028006159164665541692933970295864565714244649517547248600712783343 : Int) * 825998060162457246273244256312797339590570306367045060988352143740908122432614627678886378090721704290183909513801008916488624006163517467873131095167598340341760 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) + ((q11EdgeS002G015082P05LogUp - q11EdgeS002G015082P05LogDown) / q11EdgeS002G015082P05LogDown)) + ((q11EdgeS002G015082P05LogK : Rat) * L2.hi)) = N3.frac (66678218399690031727257825949280251313409435844104107073637092482367311241376700664104061863205093770651586613028006159164665541692933970295864565714244649517547248600712783343) (78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (930689254484 : Int) * 78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 ≤ (66678218399627596092031778258388869777797972319147051751673161204130134842509326262191078512886738109653612606121097988365949864751829431858508131214421175379433928145622489617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18925553564489358592855476257486999647725787909101390962246093216434642550905238349749741005837729229497458092622199403290446095121203443012687555546380384835204727581328801792 rfl
  have hInt114 : (66678218399627596092031778258388869777797972319147051751673161204130134842509326262191078512886738109653612606121097988365949864751829431858508131214421175379433928145622489617 : Int) * 1099511627776 < ((930689254484 : Int)+1) * 78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59847759973342638923132325896367116753047289709215742081839613851141586776545955238400891670355670608967651686144528894561938854197064137770501368782194591164795272418671198207 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) + ((q11EdgeS002G015082P05LogK : Rat) * L2.lo))) = N3.frac (930689254484) 1099511627776 := root129_rdn_cert (930689254484 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((930689254486 : Int)-1) * 78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 < (66678218399690031727257825949280251313409435844104107073637092482367311241376700664104061863205093770651586613028006159164665541692933970295864565714244649517547248600712783343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8800946945277623403856674733263655058135407839030102812918572265575084610032816578520388965231166363384018088105975109161660686441868565437931065470221023959850687313548935167 rfl
  have hInt118 : (66678218399690031727257825949280251313409435844104107073637092482367311241376700664104061863205093770651586613028006159164665541692933970295864565714244649517547248600712783343 : Int) * 1099511627776 ≤ (930689254486 : Int) * 78773313537831997515987802153854116400773077618317133044085707067576229327451193588150632676193399838465109778766728297852384949318267580783188924328574976000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69972366592554374112131127420590461342637669779287030231167134802001144717418377009630243710962233475081091690660753188690724262876399015345257858858353952040149312686451064832 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) + ((q11EdgeS002G015082P05LogUp - q11EdgeS002G015082P05LogDown) / q11EdgeS002G015082P05LogDown)) + ((q11EdgeS002G015082P05LogK : Rat) * L2.hi))) = N3.frac (930689254486) 1099511627776 := root129_rup_cert (930689254486 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G015082P05LogPositive.lo = N3.frac (232672313621) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G015082P05LogPositive.hi = N3.frac (465344627243) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (930689254484 : Int) * 274877906944 = (232672313621 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) + ((q11EdgeS002G015082P05LogK : Rat) * L2.lo))) = q11EdgeS002G015082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (930689254486 : Int) * 549755813888 = (465344627243 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082P05LogY * q11EdgeS002G015082P05LogP6) / ((1 : Rat) - (q11EdgeS002G015082P05LogY ^ 2))))) + ((q11EdgeS002G015082P05LogUp - q11EdgeS002G015082P05LogDown) / q11EdgeS002G015082P05LogDown)) + ((q11EdgeS002G015082P05LogK : Rat) * L2.hi))) = q11EdgeS002G015082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G015082P05LogValue : QI := ⟨((232672313621 : Rat) / 274877906944), ((465344627243 : Rat) / 549755813888)⟩
theorem q11EdgeS002G015082P05LogValue_exact : logI q11EdgeS002G015082P05LogArgument = q11EdgeS002G015082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P05LogArgument q11EdgeS002G015082P05LogK q11EdgeS002G015082P05LogPositive q11EdgeS002G015082P05LogValue q11EdgeS002G015082P05LogK_exact q11EdgeS002G015082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P05LogArgument = N3.frac (14728412264963467727278098337087242082520729) (6317486917894386737285735342455606506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6317486917894386737285735342455606506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6317486917894386737285735342455606506249999 rfl
  have hInt7 : (0 : Int) * 6317486917894386737285735342455606506250000 < (14728412264963467727278098337087242082520729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14728412264963467727278098337087242082520728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P05LogPositive.lo = N3.frac (232672313621) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G015082P05LogPositive.hi = N3.frac (465344627243) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G015082P05LogValue.lo = N3.frac (232672313621) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G015082P05LogValue.hi = N3.frac (465344627243) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (232672313621 : Int) * 274877906944 = (232672313621 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G015082P05LogPositive.lo = q11EdgeS002G015082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (465344627243 : Int) * 549755813888 = (465344627243 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G015082P05LogPositive.hi = q11EdgeS002G015082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P05AtanMagnitude : Rat := ((3814699636089632286277 : Rat) / 420093979225000000000)
def q11EdgeS002G015082P05AtanReduced : Rat := ((420093979225000000000 : Rat) / 3814699636089632286277)
def q11EdgeS002G015082P05AtanRatio : Rat := ((420093979225000000000 : Rat) / 3814699636089632286277)
def q11EdgeS002G015082P05AtanDown : Rat := ((121083770409 : Rat) / 1099511627776)
def q11EdgeS002G015082P05AtanUp : Rat := ((60541885205 : Rat) / 549755813888)
def q11EdgeS002G015082P05AtanIndex : Nat := 0
theorem q11EdgeS002G015082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P05AtanArgument = q11EdgeS002G015082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P05AtanArgument = N3.frac (3814699636089632286277) (420093979225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (420093979225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420093979224999999999 rfl
  have hInt5 : (0 : Int) * 420093979225000000000 ≤ (3814699636089632286277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3814699636089632286277 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P05AtanMagnitude = N3.frac (3814699636089632286277) (420093979225000000000) := rfl
  have hInt8 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3814699636089632286277 : Int) * 420093979225000000000 = (3814699636089632286277 : Int) * 420093979225000000000 := rfl
  have hBridge11 : q11EdgeS002G015082P05AtanArgument = q11EdgeS002G015082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P05AtanMagnitude = q11EdgeS002G015082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P05AtanMagnitude = N3.frac (3814699636089632286277) (420093979225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (420093979225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420093979224999999999 rfl
  have hInt5 : (1 : Int) * 420093979225000000000 < (3814699636089632286277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3394605656864632286276 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (420093979225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 420093979225000000000 * (3814699636089632286277 : Int) = (420093979225000000000 : Int) * 1 * (3814699636089632286277 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P05AtanMagnitude) = N3.frac (420093979225000000000) (3814699636089632286277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P05AtanReduced = N3.frac (420093979225000000000) (3814699636089632286277) := rfl
  have hInt14 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (420093979225000000000 : Int) * 3814699636089632286277 = (420093979225000000000 : Int) * 3814699636089632286277 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P05AtanMagnitude) = q11EdgeS002G015082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P05AtanIndex_exact : atIdx q11EdgeS002G015082P05AtanReduced = q11EdgeS002G015082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P05AtanReduced = N3.frac (420093979225000000000) (3814699636089632286277) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3814699636089632286277 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3814699636089632286276 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (420093979225000000000 : Int) * 8 < (1 : Int) * 3814699636089632286277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453947802289632286276 rfl
  have hBridge13 : q11EdgeS002G015082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082P05AtanIndex]
theorem q11EdgeS002G015082P05AtanRatio_exact : (q11EdgeS002G015082P05AtanReduced - (q11EdgeS002G015082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P05AtanReduced * ((q11EdgeS002G015082P05AtanIndex : Rat) / 4)) = q11EdgeS002G015082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P05AtanReduced = N3.frac (420093979225000000000) (3814699636089632286277) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((420093979225000000000 : Int) * 1 - (0 : Int) * 3814699636089632286277) * (3814699636089632286277 : Int) = (420093979225000000000 : Int) * 3814699636089632286277 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082P05AtanReduced - ((q11EdgeS002G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (420093979225000000000) (3814699636089632286277) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (420093979225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3814699636089632286277 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082P05AtanReduced * ((q11EdgeS002G015082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P05AtanReduced * ((q11EdgeS002G015082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (420093979225000000000 : Int) * 1 * (3814699636089632286277 : Int) = (420093979225000000000 : Int) * 3814699636089632286277 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P05AtanReduced - ((q11EdgeS002G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P05AtanReduced * ((q11EdgeS002G015082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (420093979225000000000) (3814699636089632286277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P05AtanRatio = N3.frac (420093979225000000000) (3814699636089632286277) := rfl
  have hInt35 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3814699636089632286277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (420093979225000000000 : Int) * 3814699636089632286277 = (420093979225000000000 : Int) * 3814699636089632286277 := rfl
  have hBridge38 : ((q11EdgeS002G015082P05AtanReduced - ((q11EdgeS002G015082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P05AtanReduced * ((q11EdgeS002G015082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P05AtanDown_exact : rdn q11EdgeS002G015082P05AtanRatio = q11EdgeS002G015082P05AtanDown := by
  have hBridge1 : q11EdgeS002G015082P05AtanRatio = N3.frac (420093979225000000000) (3814699636089632286277) := rfl
  have hInt2 : 0 < (3814699636089632286277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (121083770409 : Int) * 3814699636089632286277 ≤ (420093979225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1003990656801970622707 rfl
  have hInt4 : (420093979225000000000 : Int) * 1099511627776 < ((121083770409 : Int)+1) * 3814699636089632286277 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2810708979287661663569 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P05AtanRatio) = N3.frac (121083770409) 1099511627776 := root129_rdn_cert (121083770409 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121083770409 : Int) * 1099511627776 = (121083770409 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P05AtanRatio) = q11EdgeS002G015082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P05AtanUp_exact : rup q11EdgeS002G015082P05AtanRatio = q11EdgeS002G015082P05AtanUp := by
  have hBridge1 : q11EdgeS002G015082P05AtanRatio = N3.frac (420093979225000000000) (3814699636089632286277) := rfl
  have hInt2 : 0 < (3814699636089632286277 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((121083770410 : Int)-1) * 3814699636089632286277 < (420093979225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003990656801970622706 rfl
  have hInt4 : (420093979225000000000 : Int) * 1099511627776 ≤ (121083770410 : Int) * 3814699636089632286277 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2810708979287661663570 rfl
  have hBridge5 : (rup q11EdgeS002G015082P05AtanRatio) = N3.frac (121083770410) 1099511627776 := root129_rup_cert (121083770410 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P05AtanUp = N3.frac (60541885205) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (121083770410 : Int) * 549755813888 = (60541885205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P05AtanRatio) = q11EdgeS002G015082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P05AtanH0 : Rat := ((141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G015082P05AtanH1 : Rat := ((116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G015082P05AtanH2 : Rat := ((19268531200632254314709087877830825619343072927194525693002976531534633611 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G015082P05AtanH3 : Rat := ((15926380599688207257846824197828473279281005361895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G015082P05AtanH4 : Rat := ((13166232500652786105522407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P05AtanP1 : Rat := ((14661279456459424027281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082P05AtanP2 : Rat := ((214953115300399144041746488115115093032252961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082P05AtanP3 : Rat := ((3151487693455695865047149107424709463707983661274173853367357029041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082P05AtanP4 : Rat := ((46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082P05AtanP5 : Rat := ((677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082P05AtanP6 : Rat := ((9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082P05AtanH6_exact : hsum (-q11EdgeS002G015082P05AtanDown ^ 2) 6 0 = q11EdgeS002G015082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge8 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (-14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P05AtanH5_exact : hsum (-q11EdgeS002G015082P05AtanDown ^ 2) 5 1 = q11EdgeS002G015082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge8 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (-14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14661279456459424027281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH6)) = q11EdgeS002G015082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P05AtanDown ^ 2) 5 0 q11EdgeS002G015082P05AtanH6 q11EdgeS002G015082P05AtanH5 q11EdgeS002G015082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7007085ac7e13c62 : q11EdgeS002G015082P05AtanH4 = N3.frac (13166232500652786105522407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanH4_exact : hsum (-q11EdgeS002G015082P05AtanDown ^ 2) 4 2 = q11EdgeS002G015082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge8 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (-14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P05AtanH4 = N3.frac (13166232500652786105522407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7007085ac7e13c62
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14661279456459424027281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14661279456459424027281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH5) = N3.frac (-14661279456459424027281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14661279456459424027281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13166232500652786105522407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH5)) = N3.frac (13166232500652786105522407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13166232500652786105522407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13166232500652786105522407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH5)) = q11EdgeS002G015082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P05AtanDown ^ 2) 4 1 q11EdgeS002G015082P05AtanH5 q11EdgeS002G015082P05AtanH4 q11EdgeS002G015082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_30105d8f820f4bed : q11EdgeS002G015082P05AtanH3 = N3.frac (15926380599688207257846824197828473279281005361895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanH3_exact : hsum (-q11EdgeS002G015082P05AtanDown ^ 2) 3 3 = q11EdgeS002G015082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge8 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (-14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P05AtanH3 = N3.frac (15926380599688207257846824197828473279281005361895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30105d8f820f4bed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P05AtanH4 = N3.frac (13166232500652786105522407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7007085ac7e13c62
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14661279456459424027281 : Int) * (13166232500652786105522407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-21448201564532120341958423150091419562036087263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH4) = N3.frac (-21448201564532120341958423150091419562036087263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-21448201564532120341958423150091419562036087263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15926380599688207257846824197828473279281005361895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH4)) = N3.frac (15926380599688207257846824197828473279281005361895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15926380599688207257846824197828473279281005361895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15926380599688207257846824197828473279281005361895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH4)) = q11EdgeS002G015082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P05AtanDown ^ 2) 3 2 q11EdgeS002G015082P05AtanH4 q11EdgeS002G015082P05AtanH3 q11EdgeS002G015082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cc47f460484a8126 : q11EdgeS002G015082P05AtanH2 = N3.frac (19268531200632254314709087877830825619343072927194525693002976531534633611) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanH2_exact : hsum (-q11EdgeS002G015082P05AtanDown ^ 2) 2 4 = q11EdgeS002G015082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge8 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (-14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P05AtanH2 = N3.frac (19268531200632254314709087877830825619343072927194525693002976531534633611) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc47f460484a8126
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P05AtanH3 = N3.frac (15926380599688207257846824197828473279281005361895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30105d8f820f4bed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14661279456459424027281 : Int) * (15926380599688207257846824197828473279281005361895 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-33357302385994662141436926068255610951849987687456569266938336536836785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH3) = N3.frac (-33357302385994662141436926068255610951849987687456569266938336536836785) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-33357302385994662141436926068255610951849987687456569266938336536836785 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19268531200632254314709087877830825619343072927194525693002976531534633611 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH3)) = N3.frac (19268531200632254314709087877830825619343072927194525693002976531534633611) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19268531200632254314709087877830825619343072927194525693002976531534633611 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19268531200632254314709087877830825619343072927194525693002976531534633611 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH3)) = q11EdgeS002G015082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P05AtanDown ^ 2) 2 3 q11EdgeS002G015082P05AtanH3 q11EdgeS002G015082P05AtanH2 q11EdgeS002G015082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f1b8ae8b3c05de70 : q11EdgeS002G015082P05AtanH1 = N3.frac (116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanH1_exact : hsum (-q11EdgeS002G015082P05AtanDown ^ 2) 1 5 = q11EdgeS002G015082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge8 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (-14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P05AtanH1 = N3.frac (116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1b8ae8b3c05de70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P05AtanH2 = N3.frac (19268531200632254314709087877830825619343072927194525693002976531534633611) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc47f460484a8126
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14661279456459424027281 : Int) * (19268531200632254314709087877830825619343072927194525693002976531534633611 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-282501320647977110599195781210469159445156246947830708916290493067414914834279365884896403541691 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH2) = N3.frac (-282501320647977110599195781210469159445156246947830708916290493067414914834279365884896403541691) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-282501320647977110599195781210469159445156246947830708916290493067414914834279365884896403541691 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH2)) = N3.frac (116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH2)) = q11EdgeS002G015082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P05AtanDown ^ 2) 1 4 q11EdgeS002G015082P05AtanH2 q11EdgeS002G015082P05AtanH1 q11EdgeS002G015082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3175307b1f0a1724 : q11EdgeS002G015082P05AtanH0 = N3.frac (141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanH0_exact : hsum (-q11EdgeS002G015082P05AtanDown ^ 2) 0 6 = q11EdgeS002G015082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge8 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (-14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P05AtanH0 = N3.frac (141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3175307b1f0a1724
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P05AtanH1 = N3.frac (116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f1b8ae8b3c05de70
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-14661279456459424027281 : Int) * (116631783013706123199928606495693958824813279988772410220338416951019840173432392153608225570886607 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-569990388089694264651212951141315579369824953361174251889448310992772740357835166659747712313080692893970267444575175189 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH1) = N3.frac (-569990388089694264651212951141315579369824953361174251889448310992772740357835166659747712313080692893970267444575175189) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-569990388089694264651212951141315579369824953361174251889448310992772740357835166659747712313080692893970267444575175189 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH1)) = N3.frac (141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P05AtanDown ^ 2)) * q11EdgeS002G015082P05AtanH1)) = q11EdgeS002G015082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P05AtanDown ^ 2) 0 5 q11EdgeS002G015082P05AtanH1 q11EdgeS002G015082P05AtanH0 q11EdgeS002G015082P05AtanH1_exact hBridge33
theorem q11EdgeS002G015082P05AtanP0_exact : (q11EdgeS002G015082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa334c781d69d89e : q11EdgeS002G015082P05AtanP1 = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanP1_exact : (q11EdgeS002G015082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P05AtanP1 = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa334c781d69d89e
  have hBridge2 : q11EdgeS002G015082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge10 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14661279456459424027281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P05AtanP0 * (q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14661279456459424027281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14661279456459424027281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P05AtanP0 * (q11EdgeS002G015082P05AtanDown ^ 2)) = q11EdgeS002G015082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05AtanDown ^ 2) 0 q11EdgeS002G015082P05AtanP0 q11EdgeS002G015082P05AtanP1 q11EdgeS002G015082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bda987f96f7ad6e9 : q11EdgeS002G015082P05AtanP2 = N3.frac (214953115300399144041746488115115093032252961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanP2_exact : (q11EdgeS002G015082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P05AtanP2 = N3.frac (214953115300399144041746488115115093032252961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bda987f96f7ad6e9
  have hBridge2 : q11EdgeS002G015082P05AtanP1 = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa334c781d69d89e
  have hBridge3 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge10 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14661279456459424027281 : Int) * (14661279456459424027281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (214953115300399144041746488115115093032252961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P05AtanP1 * (q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (214953115300399144041746488115115093032252961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214953115300399144041746488115115093032252961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (214953115300399144041746488115115093032252961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P05AtanP1 * (q11EdgeS002G015082P05AtanDown ^ 2)) = q11EdgeS002G015082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05AtanDown ^ 2) 1 q11EdgeS002G015082P05AtanP1 q11EdgeS002G015082P05AtanP2 q11EdgeS002G015082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9f5569d0781c91a8 : q11EdgeS002G015082P05AtanP3 = N3.frac (3151487693455695865047149107424709463707983661274173853367357029041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanP3_exact : (q11EdgeS002G015082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P05AtanP3 = N3.frac (3151487693455695865047149107424709463707983661274173853367357029041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f5569d0781c91a8
  have hBridge2 : q11EdgeS002G015082P05AtanP2 = N3.frac (214953115300399144041746488115115093032252961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bda987f96f7ad6e9
  have hBridge3 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge10 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (214953115300399144041746488115115093032252961 : Int) * (14661279456459424027281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3151487693455695865047149107424709463707983661274173853367357029041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P05AtanP2 * (q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (3151487693455695865047149107424709463707983661274173853367357029041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3151487693455695865047149107424709463707983661274173853367357029041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3151487693455695865047149107424709463707983661274173853367357029041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P05AtanP2 * (q11EdgeS002G015082P05AtanDown ^ 2)) = q11EdgeS002G015082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05AtanDown ^ 2) 2 q11EdgeS002G015082P05AtanP2 q11EdgeS002G015082P05AtanP3 q11EdgeS002G015082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34db9da78d87d68e : q11EdgeS002G015082P05AtanP4 = N3.frac (46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanP4_exact : (q11EdgeS002G015082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P05AtanP4 = N3.frac (46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34db9da78d87d68e
  have hBridge2 : q11EdgeS002G015082P05AtanP3 = N3.frac (3151487693455695865047149107424709463707983661274173853367357029041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f5569d0781c91a8
  have hBridge3 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge10 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3151487693455695865047149107424709463707983661274173853367357029041 : Int) * (14661279456459424027281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P05AtanP3 * (q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P05AtanP3 * (q11EdgeS002G015082P05AtanDown ^ 2)) = q11EdgeS002G015082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05AtanDown ^ 2) 3 q11EdgeS002G015082P05AtanP3 q11EdgeS002G015082P05AtanP4 q11EdgeS002G015082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7b9770ab852a2bf1 : q11EdgeS002G015082P05AtanP5 = N3.frac (677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanP5_exact : (q11EdgeS002G015082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P05AtanP5 = N3.frac (677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b9770ab852a2bf1
  have hBridge2 : q11EdgeS002G015082P05AtanP4 = N3.frac (46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_34db9da78d87d68e
  have hBridge3 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge10 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46204841777346688600453841062322890252911402956530783464761916342526190211120999493267521 : Int) * (14661279456459424027281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P05AtanP4 * (q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P05AtanP4 * (q11EdgeS002G015082P05AtanDown ^ 2)) = q11EdgeS002G015082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05AtanDown ^ 2) 4 q11EdgeS002G015082P05AtanP4 q11EdgeS002G015082P05AtanP5 q11EdgeS002G015082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b54602401c665abc : q11EdgeS002G015082P05AtanP6 = N3.frac (9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanP6_exact : (q11EdgeS002G015082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P05AtanP6 = N3.frac (9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b54602401c665abc
  have hBridge2 : q11EdgeS002G015082P05AtanP5 = N3.frac (677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7b9770ab852a2bf1
  have hBridge3 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (121083770409 : Int) * (121083770409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14661279456459424027281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P05AtanDown ^ 2) = (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanDown) := pow_two q11EdgeS002G015082P05AtanDown
  have hBridge10 : (q11EdgeS002G015082P05AtanDown ^ 2) = N3.frac (14661279456459424027281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (677422097539171146256693305834693723688750465907506774025075566723500974040175204752840565170135500743735240401 : Int) * (14661279456459424027281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P05AtanP5 * (q11EdgeS002G015082P05AtanDown ^ 2)) = N3.frac (9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P05AtanP5 * (q11EdgeS002G015082P05AtanDown ^ 2)) = q11EdgeS002G015082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P05AtanDown ^ 2) 5 q11EdgeS002G015082P05AtanP5 q11EdgeS002G015082P05AtanP6 q11EdgeS002G015082P05AtanP5_exact hBridge19
def q11EdgeS002G015082P05AtanSeries : QI := ⟨((269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Rat) / (715 * 2 ^ 520)), ((269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G015082P05AtanShifted : QI := ⟨((269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Rat) / (715 * 2 ^ 520)), ((269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS002G015082P05AtanPositive : QI := ⟨((68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989 : Rat) / (13637542724609375 * 2 ^ 520)), ((68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS002G015082P05AtanValue : QI := ⟨((1606511006805 : Rat) / 1099511627776), ((1606511006807 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ab5ec37f3114c20b : q11EdgeS002G015082P05AtanSeries.lo = N3.frac (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca013d45a9c533aa : q11EdgeS002G015082P05AtanSeries.hi = N3.frac (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanSeries_exact : atser q11EdgeS002G015082P05AtanRatio = q11EdgeS002G015082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P05AtanRatio q11EdgeS002G015082P05AtanDown q11EdgeS002G015082P05AtanUp q11EdgeS002G015082P05AtanH0 q11EdgeS002G015082P05AtanP6 q11EdgeS002G015082P05AtanSeries
    q11EdgeS002G015082P05AtanDown_exact q11EdgeS002G015082P05AtanUp_exact q11EdgeS002G015082P05AtanH0_exact q11EdgeS002G015082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P05AtanDown = N3.frac (121083770409) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P05AtanUp = N3.frac (60541885205) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G015082P05AtanH0 = N3.frac (141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3175307b1f0a1724
  have hBridge7 : q11EdgeS002G015082P05AtanP6 = N3.frac (9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b54602401c665abc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (121083770409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121083770409 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (121083770409 : Int) * (141453752906690278166424341509024337508763993652246118953796816298742846470568430537970746718094500036080704191056536960491 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (17127753740445102041575670459747711484504506432754502454562836983552127977373443818983114252372044688334438202464933792462714947910819 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanH0) = N3.frac (17127753740445102041575670459747711484504506432754502454562836983552127977373443818983114252372044688334438202464933792462714947910819) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (121083770409 : Int) * (9931874682002702070101817274990883129538666149908417432196566687823210682435674295364678461830725546465365991494558916731830117379681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1202588833726575061773837466178666110425211258183610792736622405386443218253277395291039579800418841890103437184283818646280666555192814885659529 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanP6) = N3.frac (1202588833726575061773837466178666110425211258183610792736622405386443218253277395291039579800418841890103437184283818646280666555192814885659529) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1202588833726575061773837466178666110425211258183610792736622405386443218253277395291039579800418841890103437184283818646280666555192814885659529 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1202588833726575061773837466178666110425211258183610792736622405386443218253277395291039579800418841890103437184283818646280666555192814885659529 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanP6) / (13 : Rat)) = N3.frac (1202588833726575061773837466178666110425211258183610792736622405386443218253277395291039579800418841890103437184283818646280666555192814885659529) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((17127753740445102041575670459747711484504506432754502454562836983552127977373443818983114252372044688334438202464933792462714947910819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1202588833726575061773837466178666110425211258183610792736622405386443218253277395291039579800418841890103437184283818646280666555192814885659529 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanH0) - ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanP6) / (13 : Rat))) = N3.frac (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((17127753740445102041575670459747711484504506432754502454562836983552127977373443818983114252372044688334438202464933792462714947910819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1202588833726575061773837466178666110425211258183610792736622405386443218253277395291039579800418841890103437184283818646280666555192814885659529 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (269180388474792774616595771734152542220058736534407496008058171828670753378861912534133463015200475042594660634908593272420317937360724018379817287780606009967 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanH0) + ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanP6) / (13 : Rat))) = N3.frac (269180388474792774616595771734152542220058736534407496008058171828670753378861912534133463015200475042594660634908593272420317937360724018379817287780606009967) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60541885205 : Int) * 1099511627776 - (121083770409 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G015082P05AtanUp - q11EdgeS002G015082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((269180388474792774616595771734152542220058736534407496008058171828670753378861912534133463015200475042594660634908593272420317937360724018379817287780606009967 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanH0) + ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P05AtanUp - q11EdgeS002G015082P05AtanDown)) = N3.frac (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082P05AtanSeries.lo = N3.frac (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab5ec37f3114c20b
  have hBridge52 : q11EdgeS002G015082P05AtanSeries.hi = N3.frac (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca013d45a9c533aa
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanH0) - ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanP6) / (13 : Rat))) = q11EdgeS002G015082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanH0) + ((q11EdgeS002G015082P05AtanDown * q11EdgeS002G015082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P05AtanUp - q11EdgeS002G015082P05AtanDown)) = q11EdgeS002G015082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5c4c760cd75f5ef6 : q11EdgeS002G015082P05AtanShifted.lo = N3.frac (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d54fa0d7566a1ab4 : q11EdgeS002G015082P05AtanShifted.hi = N3.frac (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanShifted_exact : atanS q11EdgeS002G015082P05AtanReduced = q11EdgeS002G015082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P05AtanReduced q11EdgeS002G015082P05AtanRatio q11EdgeS002G015082P05AtanIndex q11EdgeS002G015082P05AtanSeries q11EdgeS002G015082P05AtanShifted
    q11EdgeS002G015082P05AtanIndex_exact q11EdgeS002G015082P05AtanRatio_exact q11EdgeS002G015082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P05AtanSeries.lo = N3.frac (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ab5ec37f3114c20b
  have hBridge5 : q11EdgeS002G015082P05AtanSeries.hi = N3.frac (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ca013d45a9c533aa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082P05AtanSeries.lo) = N3.frac (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082P05AtanSeries.hi) = N3.frac (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082P05AtanShifted.lo = N3.frac (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c4c760cd75f5ef6
  have hBridge17 : q11EdgeS002G015082P05AtanShifted.hi = N3.frac (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d54fa0d7566a1ab4
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082P05AtanSeries.lo) = q11EdgeS002G015082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082P05AtanSeries.hi) = q11EdgeS002G015082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d584d31e2a42c00b : q11EdgeS002G015082P05AtanPositive.lo = N3.frac (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1e8e91698a36b73 : q11EdgeS002G015082P05AtanPositive.hi = N3.frac (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P05AtanPositive_exact : atanP q11EdgeS002G015082P05AtanMagnitude = q11EdgeS002G015082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P05AtanMagnitude q11EdgeS002G015082P05AtanReduced q11EdgeS002G015082P05AtanShifted q11EdgeS002G015082P05AtanPositive
    q11EdgeS002G015082P05AtanReduced_exact q11EdgeS002G015082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P05AtanMagnitude = N3.frac (3814699636089632286277) (420093979225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (420093979225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420093979224999999999 rfl
  have hInt7 : (1 : Int) * 420093979225000000000 < (3814699636089632286277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3394605656864632286276 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P05AtanShifted.lo = N3.frac (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c4c760cd75f5ef6
  have hBridge24 : q11EdgeS002G015082P05AtanShifted.hi = N3.frac (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d54fa0d7566a1ab4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (269180388477024824830071706179590384239360850443017743680063626201535050604994053327389595433586493906285057394287869528172123672730969320990508411774603485807 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P05AtanShifted.hi) = N3.frac (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (269180388474660489844885848477357420098779083262260722769657974641469724914269403780125602501718460688816614562300681894330046717309633145058746078143183461777 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P05AtanShifted.lo) = N3.frac (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P05AtanPositive.lo = N3.frac (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d584d31e2a42c00b
  have hBridge46 : q11EdgeS002G015082P05AtanPositive.hi = N3.frac (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1e8e91698a36b73
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P05AtanShifted.hi) = q11EdgeS002G015082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P05AtanShifted.lo) = q11EdgeS002G015082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P05AtanValue_exact : atanI q11EdgeS002G015082P05AtanArgument = q11EdgeS002G015082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P05AtanArgument q11EdgeS002G015082P05AtanMagnitude q11EdgeS002G015082P05AtanPositive q11EdgeS002G015082P05AtanValue
    q11EdgeS002G015082P05AtanMagnitude_exact q11EdgeS002G015082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P05AtanArgument = N3.frac (3814699636089632286277) (420093979225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (420093979225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420093979224999999999 rfl
  have hInt7 : (0 : Int) * 420093979225000000000 ≤ (3814699636089632286277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3814699636089632286277 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P05AtanPositive.lo = N3.frac (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d584d31e2a42c00b
  have hBridge10 : q11EdgeS002G015082P05AtanPositive.hi = N3.frac (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1e8e91698a36b73
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1606511006805 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21784740850425135786596682746866048335029157169568130404219075576368043450660376519862492627271401009236355610133591604013232837508905293184255826719880629843059503964094464 rfl
  have hInt13 : (68393959726172969855698733263170662022137304592164272844766702790951790540952274334992808808171596732557078097853618889148094936224616323051328634268346337544319344151374989 : Int) * 1099511627776 < ((1606511006805 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25024744842489692954591929917768619541668824088847696085391990987406669837926469614968269692989028438021323972890517411418573931097255827478342117808196170156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P05AtanPositive.lo) = N3.frac (1606511006805) 1099511627776 := root129_rdn_cert (1606511006805 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1606511006807 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 24558953843373094612811555312487525164558817401489308886418819455502351388908413049969932470063897026997178262956752388976481310226729405893929486748716498188546876477800447 rfl
  have hInt17 : (68393959726218065966947830772930878334662327382293267048072419632822508240194241593075354114800612529421349608734461816143639257514319848779041606664832877858897897838859123 : Int) * 1099511627776 ≤ (1606511006807 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22250531849541734128377057352147142712139163856926517603192247108272361899678433084860829850196532420260501320067356626455325458379431714768668457779360301811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS002G015082P05AtanPositive.hi) = N3.frac (1606511006807) 1099511627776 := root129_rup_cert (1606511006807 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P05AtanValue.lo = N3.frac (1606511006805) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082P05AtanValue.hi = N3.frac (1606511006807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1606511006805 : Int) * 1099511627776 = (1606511006805 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P05AtanPositive.lo) = q11EdgeS002G015082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1606511006807 : Int) * 1099511627776 = (1606511006807 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P05AtanPositive.hi) = q11EdgeS002G015082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P05 : EV := ⟨⟨((-693971748649 : Rat) / 1099511627776), ((-346985874323 : Rat) / 549755813888)⟩, ⟨((232672313621 : Rat) / 549755813888), ((465344627243 : Rat) / 1099511627776)⟩, ⟨((1606511006805 : Rat) / 1099511627776), ((1606511006807 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082P05AtU_exact : edge q11EdgeS002G015082P05U q11EdgeS002G015082Y = q11EdgeS002G015082P05 := by
  refine q11Edge082_exact q11EdgeS002G015082P05U q11EdgeS002G015082Y q11EdgeS002G015082P05LogArgument q11EdgeS002G015082P05AtanArgument q11EdgeS002G015082P05LogValue q11EdgeS002G015082P05AtanValue q11EdgeS002G015082P05
    q11EdgeS002G015082P05LogArgument_exact q11EdgeS002G015082P05AtanArgument_exact q11EdgeS002G015082P05LogValue_exact q11EdgeS002G015082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P05U = N3.frac (3814699636089632286277) (2513461143104143302500) := rfl
  have hBridge5 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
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
  have hInt17 : 0 < (2513461143104143302500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2513461143104143302499 rfl
  have hInt18 : (0 : Int) * 2513461143104143302500 ≤ (3814699636089632286277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3814699636089632286277 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P05LogValue.lo = N3.frac (232672313621) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G015082P05LogValue.hi = N3.frac (465344627243) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (232672313621 : Int) * (549755813888 : Int) = (232672313621 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.lo) = N3.frac (232672313621) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (465344627243 : Int) * (1099511627776 : Int) = (465344627243 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.hi) = N3.frac (465344627243) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P05AtanValue.lo = N3.frac (1606511006805) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082P05AtanValue.hi = N3.frac (1606511006807) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((232672313621 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-317083500267 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.lo) - (1 : Rat)) = N3.frac (-317083500267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (9273757559752222416180346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3814699636089632286277 : Int) * (-317083500267 : Int) * (9273757559752222416180346880000 : Int) = (-8117975255560749811286207717691 : Int) * 2513461143104143302500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.lo) - (1 : Rat))) = N3.frac (-8117975255560749811286207717691) (9273757559752222416180346880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1606511006805 : Int) * (8636186727519257125067948032 : Int) = (2109017504742104698831640625 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P05AtanValue.lo) = N3.frac (2109017504742104698831640625) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9273757559752222416180346880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (47647926772520039310719713280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8117975255560749811286207717691 : Int) * 8636186727519257125067948032 + (2109017504742104698831640625 : Int) * 9273757559752222416180346880000) * (47647926772520039310719713280000 : Int) = (-30073638355855688623054567239171 : Int) * 9273757559752222416180346880000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P05AtanValue.lo)) = N3.frac (-30073638355855688623054567239171) (47647926772520039310719713280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((465344627243 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-634167000533 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.hi) - (1 : Rat)) = N3.frac (-634167000533) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2513461143104143302500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3814699636089632286277 : Int) * (-634167000533 : Int) * (2763579752806162280021743370240000 : Int) = (-2419156626153288744127200267585641 : Int) * 2513461143104143302500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.hi) - (1 : Rat))) = N3.frac (-2419156626153288744127200267585641) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1606511006807 : Int) * (8636186727519257125067948032 : Int) = (2109017504744730286201796875 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P05AtanValue.hi) = N3.frac (2109017504744730286201796875) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2419156626153288744127200267585641 : Int) * 8636186727519257125067948032 + (2109017504744730286201796875 : Int) * 2763579752806162280021743370240000) * (2763579752806162280021743370240000 : Int) = (-1744271024634975052542625267585641 : Int) * 2763579752806162280021743370240000 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P05AtanValue.hi)) = N3.frac (-1744271024634975052542625267585641) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (47647926772520039310719713280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-693971748649 : Int) * 47647926772520039310719713280000 ≤ (-30073638355855688623054567239171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31597981570248769225358839906304 rfl
  have hInt80 : (-30073638355855688623054567239171 : Int) * 1099511627776 < ((-693971748649 : Int)+1) * 47647926772520039310719713280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16049945202271270085360873373695 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P05AtanValue.lo))) = N3.frac (-693971748649) 1099511627776 := root129_rdn_cert (-693971748649 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2763579752806162280021743370240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-693971748646 : Int)-1) * 2763579752806162280021743370240000 < (-1744271024634975052542625267585641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1423626461648684239456234670915583 rfl
  have hInt84 : (-1744271024634975052542625267585641 : Int) * 1099511627776 ≤ (-693971748646 : Int) * 2763579752806162280021743370240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1339953291157478040565508699324416 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P05AtanValue.hi))) = N3.frac (-693971748646) 1099511627776 := root129_rup_cert (-693971748646 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P05.g.lo = N3.frac (-693971748649) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-693971748649 : Int) * 1099511627776 = (-693971748649 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P05AtanValue.lo))) = q11EdgeS002G015082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P05.g.hi = N3.frac (-346985874323) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-693971748646 : Int) * 549755813888 = (-346985874323 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P05AtanValue.hi))) = q11EdgeS002G015082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P05.l.lo = N3.frac (232672313621) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (232672313621 : Int) * 549755813888 = (232672313621 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.lo) = q11EdgeS002G015082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P05.l.hi = N3.frac (465344627243) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (465344627243 : Int) * 1099511627776 = (465344627243 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P05LogValue.hi) = q11EdgeS002G015082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P05.a.lo = N3.frac (1606511006805) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1606511006805 : Int) * 1099511627776 = (1606511006805 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082P05AtanValue.lo = q11EdgeS002G015082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P05.a.hi = N3.frac (1606511006807) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1606511006807 : Int) * 1099511627776 = (1606511006807 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082P05AtanValue.hi = q11EdgeS002G015082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P05_exact : edge (q11EdgeS002G015082X - pinnedEdge 5) q11EdgeS002G015082Y = q11EdgeS002G015082P05 := by
  rw [q11EdgeS002G015082P05U_exact]
  exact q11EdgeS002G015082P05AtU_exact

end Li2Lean.P0.Q11Data
end
