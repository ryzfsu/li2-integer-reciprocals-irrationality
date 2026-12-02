/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G036.Coordinates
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
def q11EdgeS004G036082P00U : Rat := ((19155340472924343 : Rat) / 13059213144222500)
def q11EdgeS004G036082P00LogArgument : Rat := ((543091550969288158165674201981649 : Rat) / 170543047946233714585129506250000)
def q11EdgeS004G036082P00AtanArgument : Rat := ((19155340472924343 : Rat) / 13272696875000000)
theorem q11EdgeS004G036082P00U_exact : q11EdgeS004G036082X - pinnedEdge 0 = q11EdgeS004G036082P00U := by
  have hBridge1 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5605035939744992 : Int) * 32 - (8 : Int) * 3264803286055625) * (13059213144222500 : Int) = (19155340472924343 : Int) * 3264803286055625 * 32 := rfl
  have hBridge7 : (q11EdgeS004G036082X - pinnedEdge 0) = N3.frac (19155340472924343) (13059213144222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082P00U = N3.frac (19155340472924343) (13059213144222500) := rfl
  have hInt9 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19155340472924343 : Int) * 13059213144222500 = (19155340472924343 : Int) * 13059213144222500 := rfl
  have hBridge12 : (q11EdgeS004G036082X - pinnedEdge 0) = q11EdgeS004G036082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G036082P00LogArgument_exact : q11EdgeS004G036082P00U ^ 2 + q11EdgeS004G036082Y ^ 2 = q11EdgeS004G036082P00LogArgument := by
  have hBridge1 : q11EdgeS004G036082P00U = N3.frac (19155340472924343) (13059213144222500) := rfl
  have hInt2 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19155340472924343 : Int) * (19155340472924343 : Int) * (170543047946233714585129506250000 : Int) = (366927068633653392540674201981649 : Int) * 13059213144222500 * 13059213144222500 := rfl
  have hBridge6 : (q11EdgeS004G036082P00U * q11EdgeS004G036082P00U) = N3.frac (366927068633653392540674201981649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00U ^ 2) = (q11EdgeS004G036082P00U * q11EdgeS004G036082P00U) := pow_two q11EdgeS004G036082P00U
  have hBridge8 : (q11EdgeS004G036082P00U ^ 2) = N3.frac (366927068633653392540674201981649) (170543047946233714585129506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt10 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5309078750000 : Int) * (5309078750000 : Int) * (27286887671397394333620721 : Int) = (28186317173701562500000000 : Int) * 5223685257689 * 5223685257689 := rfl
  have hBridge14 : (q11EdgeS004G036082Y * q11EdgeS004G036082Y) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G036082Y ^ 2) = (q11EdgeS004G036082Y * q11EdgeS004G036082Y) := pow_two q11EdgeS004G036082Y
  have hBridge16 : (q11EdgeS004G036082Y ^ 2) = N3.frac (28186317173701562500000000) (27286887671397394333620721) := hBridge15.trans hBridge14
  have hInt17 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27286887671397394333620721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((366927068633653392540674201981649 : Int) * 27286887671397394333620721 + (28186317173701562500000000 : Int) * 170543047946233714585129506250000) * (170543047946233714585129506250000 : Int) = (543091550969288158165674201981649 : Int) * 170543047946233714585129506250000 * 27286887671397394333620721 := rfl
  have hBridge21 : ((q11EdgeS004G036082P00U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = N3.frac (543091550969288158165674201981649) (170543047946233714585129506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082P00LogArgument = N3.frac (543091550969288158165674201981649) (170543047946233714585129506250000) := rfl
  have hInt23 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543091550969288158165674201981649 : Int) * 170543047946233714585129506250000 = (543091550969288158165674201981649 : Int) * 170543047946233714585129506250000 := rfl
  have hBridge26 : ((q11EdgeS004G036082P00U ^ 2) + (q11EdgeS004G036082Y ^ 2)) = q11EdgeS004G036082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G036082P00AtanArgument_exact : q11EdgeS004G036082P00U / q11EdgeS004G036082Y = q11EdgeS004G036082P00AtanArgument := by
  have hBridge1 : q11EdgeS004G036082P00U = N3.frac (19155340472924343) (13059213144222500) := rfl
  have hBridge2 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
  have hInt3 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5309078750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19155340472924343 : Int) * 5223685257689 * (13272696875000000 : Int) = (19155340472924343 : Int) * 13059213144222500 * (5309078750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G036082P00U / q11EdgeS004G036082Y) = N3.frac (19155340472924343) (13272696875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G036082P00AtanArgument = N3.frac (19155340472924343) (13272696875000000) := rfl
  have hInt10 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19155340472924343 : Int) * 13272696875000000 = (19155340472924343 : Int) * 13272696875000000 := rfl
  have hBridge13 : (q11EdgeS004G036082P00U / q11EdgeS004G036082Y) = q11EdgeS004G036082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G036082P00LogK : Int := 2
def q11EdgeS004G036082P00LogDown : Rat := ((875344205507 : Rat) / 1099511627776)
def q11EdgeS004G036082P00LogUp : Rat := ((218836051377 : Rat) / 274877906944)
def q11EdgeS004G036082P00LogY : Rat := ((-224167422269 : Rat) / 1974855833283)
theorem q11EdgeS004G036082P00LogK_exact : logRed q11EdgeS004G036082P00LogArgument = q11EdgeS004G036082P00LogK := by
  have hBridge1 : q11EdgeS004G036082P00LogArgument = N3.frac (543091550969288158165674201981649) (170543047946233714585129506250000) := rfl
  have hInt2 : (170543047946233714585129506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (77925605448141484147918312920849 : Int) * 543091550969288158165674201981649 + (-248152817911371122312148652477454 : Int) * 170543047946233714585129506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G036082P00LogArgument.num = (543091550969288158165674201981649 : Int) ∧ q11EdgeS004G036082P00LogArgument.den = (170543047946233714585129506250000 : Nat) := N3.canonical hInt2 (77925605448141484147918312920849) (-248152817911371122312148652477454) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 543091550969288158165674201981649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (543091550969288158165674201981649 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 543091550969288158165674201981649 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 107 ≤ 170543047946233714585129506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (170543047946233714585129506250000 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 170543047946233714585129506250000 = 107 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (341086095892467429170259012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (543091550969288158165674201981649 : Int) * 1 * (341086095892467429170259012500000 : Int) = (543091550969288158165674201981649 : Int) * 170543047946233714585129506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G036082P00LogArgument / pow2z (1 : Int)) = N3.frac (543091550969288158165674201981649) (341086095892467429170259012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (341086095892467429170259012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341086095892467429170259012499999 rfl
  have hInt41 : (4 : Int) * 341086095892467429170259012500000 < (543091550969288158165674201981649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264930269337994757815986555944946 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G036082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (108 : Int) - 107 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G036082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G036082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 543091550969288158165674201981649 : Int) - (Nat.log2 170543047946233714585129506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G036082P00LogArgument (1) he hBridge42
theorem q11EdgeS004G036082P00LogDown_exact : rdn (q11EdgeS004G036082P00LogArgument / pow2z q11EdgeS004G036082P00LogK) = q11EdgeS004G036082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogArgument = N3.frac (543091550969288158165674201981649) (170543047946233714585129506250000) := rfl
  have hInt10 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (543091550969288158165674201981649 : Int) * 1 * (682172191784934858340518025000000 : Int) = (543091550969288158165674201981649 : Int) * 170543047946233714585129506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P00LogArgument / pow2z q11EdgeS004G036082P00LogK) = N3.frac (543091550969288158165674201981649) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (682172191784934858340518025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (875344205507 : Int) * 682172191784934858340518025000000 ≤ (543091550969288158165674201981649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681857582911045048894933195682624 rfl
  have hInt18 : (543091550969288158165674201981649 : Int) * 1099511627776 < ((875344205507 : Int)+1) * 682172191784934858340518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314608873889809445584829317375 rfl
  have hBridge19 : (rdn (q11EdgeS004G036082P00LogArgument / pow2z q11EdgeS004G036082P00LogK)) = N3.frac (875344205507) 1099511627776 := root129_rdn_cert (875344205507 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P00LogDown = N3.frac (875344205507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (875344205507 : Int) * 1099511627776 = (875344205507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G036082P00LogArgument / pow2z q11EdgeS004G036082P00LogK)) = q11EdgeS004G036082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P00LogUp_exact : rup (q11EdgeS004G036082P00LogArgument / pow2z q11EdgeS004G036082P00LogK) = q11EdgeS004G036082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G036082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G036082P00LogK]
  have hBridge8 : pow2z q11EdgeS004G036082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogArgument = N3.frac (543091550969288158165674201981649) (170543047946233714585129506250000) := rfl
  have hInt10 : (170543047946233714585129506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (682172191784934858340518025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (543091550969288158165674201981649 : Int) * 1 * (682172191784934858340518025000000 : Int) = (543091550969288158165674201981649 : Int) * 170543047946233714585129506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P00LogArgument / pow2z q11EdgeS004G036082P00LogK) = N3.frac (543091550969288158165674201981649) (682172191784934858340518025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (682172191784934858340518025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((875344205508 : Int)-1) * 682172191784934858340518025000000 < (543091550969288158165674201981649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 681857582911045048894933195682623 rfl
  have hInt18 : (543091550969288158165674201981649 : Int) * 1099511627776 ≤ (875344205508 : Int) * 682172191784934858340518025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314608873889809445584829317376 rfl
  have hBridge19 : (rup (q11EdgeS004G036082P00LogArgument / pow2z q11EdgeS004G036082P00LogK)) = N3.frac (875344205508) 1099511627776 := root129_rup_cert (875344205508 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G036082P00LogUp = N3.frac (218836051377) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (875344205508 : Int) * 274877906944 = (218836051377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G036082P00LogArgument / pow2z q11EdgeS004G036082P00LogK)) = q11EdgeS004G036082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G036082P00LogY_exact : logCoordinate q11EdgeS004G036082P00LogDown = q11EdgeS004G036082P00LogY := by
  have hBridge1 : q11EdgeS004G036082P00LogDown = N3.frac (875344205507) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((875344205507 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-224167422269 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G036082P00LogDown - (1 : Rat)) = N3.frac (-224167422269) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((875344205507 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1974855833283 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G036082P00LogDown + (1 : Rat)) = N3.frac (1974855833283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-224167422269 : Int) * 1099511627776 * (1974855833283 : Int) = (-224167422269 : Int) * 1099511627776 * (1974855833283 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G036082P00LogDown - (1 : Rat)) / (q11EdgeS004G036082P00LogDown + (1 : Rat))) = N3.frac (-224167422269) (1974855833283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G036082P00LogDown = ((q11EdgeS004G036082P00LogDown - (1 : Rat)) / (q11EdgeS004G036082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G036082P00LogDown = N3.frac (-224167422269) (1974855833283) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt23 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-224167422269 : Int) * 1974855833283 = (-224167422269 : Int) * 1974855833283 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G036082P00LogDown = q11EdgeS004G036082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G036082P00LogH0 : Rat := ((16613883254458396504440408740850903498725159486728315287395405462553282141435733854244120257159024477437737492795646408063548 : Rat) / 16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565)
def q11EdgeS004G036082P00LogH1 : Rat := ((1424881899121071443217189131022601261997158985713217495518488249851738772711503745364776331882987903 : Rat) / 4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085)
def q11EdgeS004G036082P00LogH2 : Rat := ((219534411908925655966052803697640482686367082442598366330128356253658204128 : Rat) / 1087561481264020283059837794059349231515951217014300507393573204823171747765)
def q11EdgeS004G036082P00LogH3 : Rat := ((56336392267277780024368616782768708040010293958605 : Rat) / 390401123642066041676849624180199009474663138852639)
def q11EdgeS004G036082P00LogH4 : Rat := ((1605661869764124763337564 : Rat) / 14300203728256938398712993)
def q11EdgeS004G036082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P00LogP1 : Rat := ((50251033206728157108361 : Rat) / 3900055562251892290558089)
def q11EdgeS004G036082P00LogP2 : Rat := ((2525166338343695932499397315245188653096106321 : Rat) / 15210433388651923701695439903124636732779083331921)
def q11EdgeS004G036082P00LogP3 : Rat := ((126892217520621213163853229251755423630911036757233884254527574049881 : Rat) / 59321535341673833621445697857782685355415520928052754948740356626718458969)
def q11EdgeS004G036082P00LogP4 : Rat := ((6376465036304109042628123505506079482168077845073929226243813686930938997790787650936155041 : Rat) / 231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241)
def q11EdgeS004G036082P00LogP5 : Rat := ((320423956280858847357750922711757650388928246163644280899522348687693965334585697565425291254405549935282133397801 : Rat) / 902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449)
def q11EdgeS004G036082P00LogP6 : Rat := ((16101634867300649182228288640931296653480845164123652448190323504630031393000605189476201363740542841279537803994284687325655839876114161 : Rat) / 3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961)
theorem q11EdgeS004G036082P00LogH6_exact : hsum (q11EdgeS004G036082P00LogY ^ 2) 6 0 = q11EdgeS004G036082P00LogH6 := by
  have hBridge1 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt2 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge6 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge8 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G036082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G036082P00LogH5_exact : hsum (q11EdgeS004G036082P00LogY ^ 2) 5 1 = q11EdgeS004G036082P00LogH5 := by
  have hBridge1 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt2 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge6 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge8 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50251033206728157108361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3900055562251892290558089 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH6)) = q11EdgeS004G036082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 5 0 q11EdgeS004G036082P00LogH6 q11EdgeS004G036082P00LogH5 q11EdgeS004G036082P00LogH6_exact hBridge32
theorem q11EdgeS004G036082P00LogH4_exact : hsum (q11EdgeS004G036082P00LogY ^ 2) 4 2 = q11EdgeS004G036082P00LogH4 := by
  have hBridge1 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt2 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge6 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge8 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogH4 = N3.frac (1605661869764124763337564) (14300203728256938398712993) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42900611184770815196138979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50251033206728157108361 : Int) * (1 : Int) * (42900611184770815196138979 : Int) = (50251033206728157108361 : Int) * 3900055562251892290558089 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH5) = N3.frac (50251033206728157108361) (42900611184770815196138979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42900611184770815196138979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14300203728256938398712993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42900611184770815196138979 + (50251033206728157108361 : Int) * 9) * (14300203728256938398712993 : Int) = (1605661869764124763337564 : Int) * 9 * 42900611184770815196138979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH5)) = N3.frac (1605661869764124763337564) (14300203728256938398712993) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14300203728256938398712993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14300203728256938398712993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1605661869764124763337564 : Int) * 14300203728256938398712993 = (1605661869764124763337564 : Int) * 14300203728256938398712993 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH5)) = q11EdgeS004G036082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 4 1 q11EdgeS004G036082P00LogH5 q11EdgeS004G036082P00LogH4 q11EdgeS004G036082P00LogH5_exact hBridge32
theorem q11EdgeS004G036082P00LogH3_exact : hsum (q11EdgeS004G036082P00LogY ^ 2) 3 3 = q11EdgeS004G036082P00LogH3 := by
  have hBridge1 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt2 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge6 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge8 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogH3 = N3.frac (56336392267277780024368616782768708040010293958605) (390401123642066041676849624180199009474663138852639) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P00LogH4 = N3.frac (1605661869764124763337564) (14300203728256938398712993) := rfl
  have hInt19 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14300203728256938398712993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55771589091723720239549946311457001353523305550377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50251033206728157108361 : Int) * (1605661869764124763337564 : Int) * (55771589091723720239549946311457001353523305550377 : Int) = (80686167936294254974095781615958098069569772604 : Int) * 3900055562251892290558089 * 14300203728256938398712993 := rfl
  have hBridge23 : ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH4) = N3.frac (80686167936294254974095781615958098069569772604) (55771589091723720239549946311457001353523305550377) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55771589091723720239549946311457001353523305550377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390401123642066041676849624180199009474663138852639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55771589091723720239549946311457001353523305550377 + (80686167936294254974095781615958098069569772604 : Int) * 7) * (390401123642066041676849624180199009474663138852639 : Int) = (56336392267277780024368616782768708040010293958605 : Int) * 7 * 55771589091723720239549946311457001353523305550377 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH4)) = N3.frac (56336392267277780024368616782768708040010293958605) (390401123642066041676849624180199009474663138852639) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390401123642066041676849624180199009474663138852639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390401123642066041676849624180199009474663138852639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56336392267277780024368616782768708040010293958605 : Int) * 390401123642066041676849624180199009474663138852639 = (56336392267277780024368616782768708040010293958605 : Int) * 390401123642066041676849624180199009474663138852639 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH4)) = q11EdgeS004G036082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 3 2 q11EdgeS004G036082P00LogH4 q11EdgeS004G036082P00LogH3 q11EdgeS004G036082P00LogH4_exact hBridge32
theorem q11EdgeS004G036082P00LogH2_exact : hsum (q11EdgeS004G036082P00LogY ^ 2) 2 4 = q11EdgeS004G036082P00LogH2 := by
  have hBridge1 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt2 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge6 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge8 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogH2 = N3.frac (219534411908925655966052803697640482686367082442598366330128356253658204128) (1087561481264020283059837794059349231515951217014300507393573204823171747765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P00LogH3 = N3.frac (56336392267277780024368616782768708040010293958605) (390401123642066041676849624180199009474663138852639) := rfl
  have hInt19 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (390401123642066041676849624180199009474663138852639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217512296252804056611967558811869846303190243402860101478714640964634349553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50251033206728157108361 : Int) * (56336392267277780024368616782768708040010293958605 : Int) * (217512296252804056611967558811869846303190243402860101478714640964634349553 : Int) = (404423131224319870817048977154127276635367807947652970282743057804770915 : Int) * 3900055562251892290558089 * 390401123642066041676849624180199009474663138852639 := rfl
  have hBridge23 : ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH3) = N3.frac (404423131224319870817048977154127276635367807947652970282743057804770915) (217512296252804056611967558811869846303190243402860101478714640964634349553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217512296252804056611967558811869846303190243402860101478714640964634349553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1087561481264020283059837794059349231515951217014300507393573204823171747765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217512296252804056611967558811869846303190243402860101478714640964634349553 + (404423131224319870817048977154127276635367807947652970282743057804770915 : Int) * 5) * (1087561481264020283059837794059349231515951217014300507393573204823171747765 : Int) = (219534411908925655966052803697640482686367082442598366330128356253658204128 : Int) * 5 * 217512296252804056611967558811869846303190243402860101478714640964634349553 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH3)) = N3.frac (219534411908925655966052803697640482686367082442598366330128356253658204128) (1087561481264020283059837794059349231515951217014300507393573204823171747765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1087561481264020283059837794059349231515951217014300507393573204823171747765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1087561481264020283059837794059349231515951217014300507393573204823171747765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (219534411908925655966052803697640482686367082442598366330128356253658204128 : Int) * 1087561481264020283059837794059349231515951217014300507393573204823171747765 = (219534411908925655966052803697640482686367082442598366330128356253658204128 : Int) * 1087561481264020283059837794059349231515951217014300507393573204823171747765 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH3)) = q11EdgeS004G036082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 2 3 q11EdgeS004G036082P00LogH3 q11EdgeS004G036082P00LogH2 q11EdgeS004G036082P00LogH3_exact hBridge32
theorem q11EdgeS004G036082P00LogH1_exact : hsum (q11EdgeS004G036082P00LogY ^ 2) 1 5 = q11EdgeS004G036082P00LogH1 := by
  have hBridge1 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt2 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge6 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge8 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogH1 = N3.frac (1424881899121071443217189131022601261997158985713217495518488249851738772711503745364776331882987903) (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P00LogH2 = N3.frac (219534411908925655966052803697640482686367082442598366330128356253658204128) (1087561481264020283059837794059349231515951217014300507393573204823171747765) := rfl
  have hInt19 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1087561481264020283059837794059349231515951217014300507393573204823171747765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50251033206728157108361 : Int) * (219534411908925655966052803697640482686367082442598366330128356253658204128 : Int) * (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 : Int) = (11031831022854960528296787435093897596842011005759827435404210907539025022014088083313888753514208 : Int) * 3900055562251892290558089 * 1087561481264020283059837794059349231515951217014300507393573204823171747765 := rfl
  have hBridge23 : ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH2) = N3.frac (11031831022854960528296787435093897596842011005759827435404210907539025022014088083313888753514208) (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 + (11031831022854960528296787435093897596842011005759827435404210907539025022014088083313888753514208 : Int) * 3) * (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 : Int) = (1424881899121071443217189131022601261997158985713217495518488249851738772711503745364776331882987903 : Int) * 3 * 4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH2)) = N3.frac (1424881899121071443217189131022601261997158985713217495518488249851738772711503745364776331882987903) (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1424881899121071443217189131022601261997158985713217495518488249851738772711503745364776331882987903 : Int) * 4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 = (1424881899121071443217189131022601261997158985713217495518488249851738772711503745364776331882987903 : Int) * 4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH2)) = q11EdgeS004G036082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 1 4 q11EdgeS004G036082P00LogH2 q11EdgeS004G036082P00LogH1 q11EdgeS004G036082P00LogH2_exact hBridge32
theorem q11EdgeS004G036082P00LogH0_exact : hsum (q11EdgeS004G036082P00LogY ^ 2) 0 6 = q11EdgeS004G036082P00LogH0 := by
  have hBridge1 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt2 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge6 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge8 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G036082P00LogH0 = N3.frac (16613883254458396504440408740850903498725159486728315287395405462553282141435733854244120257159024477437737492795646408063548) (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G036082P00LogH1 = N3.frac (1424881899121071443217189131022601261997158985713217495518488249851738772711503745364776331882987903) (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085) := rfl
  have hInt19 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50251033206728157108361 : Int) * (1424881899121071443217189131022601261997158985713217495518488249851738772711503745364776331882987903 : Int) * (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 : Int) = (71601787628398841190825243982536142197652597762608332607233833392974766524789659158224299618719738411116755939657223156983 : Int) * 3900055562251892290558089 * 4241550204294649448066677030762522093200950924122373004249252116832599243068468971844387329388421085 := rfl
  have hBridge23 : ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH1) = N3.frac (71601787628398841190825243982536142197652597762608332607233833392974766524789659158224299618719738411116755939657223156983) (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 + (71601787628398841190825243982536142197652597762608332607233833392974766524789659158224299618719738411116755939657223156983 : Int) * 1) * (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 : Int) = (16613883254458396504440408740850903498725159486728315287395405462553282141435733854244120257159024477437737492795646408063548 : Int) * 1 * 16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH1)) = N3.frac (16613883254458396504440408740850903498725159486728315287395405462553282141435733854244120257159024477437737492795646408063548) (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16613883254458396504440408740850903498725159486728315287395405462553282141435733854244120257159024477437737492795646408063548 : Int) * 16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 = (16613883254458396504440408740850903498725159486728315287395405462553282141435733854244120257159024477437737492795646408063548 : Int) * 16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G036082P00LogY ^ 2) * q11EdgeS004G036082P00LogH1)) = q11EdgeS004G036082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 0 5 q11EdgeS004G036082P00LogH1 q11EdgeS004G036082P00LogH0 q11EdgeS004G036082P00LogH1_exact hBridge32
theorem q11EdgeS004G036082P00LogP0_exact : (q11EdgeS004G036082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P00LogP0 := by
  have hBridge1 : q11EdgeS004G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G036082P00LogP1_exact : (q11EdgeS004G036082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P00LogP1 := by
  have hBridge1 : q11EdgeS004G036082P00LogP1 = N3.frac (50251033206728157108361) (3900055562251892290558089) := rfl
  have hBridge2 : q11EdgeS004G036082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt4 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge8 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge10 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (50251033206728157108361 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1 * 3900055562251892290558089 := rfl
  have hBridge15 : (q11EdgeS004G036082P00LogP0 * (q11EdgeS004G036082P00LogY ^ 2)) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50251033206728157108361 : Int) * 3900055562251892290558089 = (50251033206728157108361 : Int) * 3900055562251892290558089 := rfl
  have hBridge19 : (q11EdgeS004G036082P00LogP0 * (q11EdgeS004G036082P00LogY ^ 2)) = q11EdgeS004G036082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 0 q11EdgeS004G036082P00LogP0 q11EdgeS004G036082P00LogP1 q11EdgeS004G036082P00LogP0_exact hBridge19
theorem q11EdgeS004G036082P00LogP2_exact : (q11EdgeS004G036082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P00LogP2 := by
  have hBridge1 : q11EdgeS004G036082P00LogP2 = N3.frac (2525166338343695932499397315245188653096106321) (15210433388651923701695439903124636732779083331921) := rfl
  have hBridge2 : q11EdgeS004G036082P00LogP1 = N3.frac (50251033206728157108361) (3900055562251892290558089) := rfl
  have hBridge3 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt4 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge8 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge10 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge9.trans hBridge8
  have hInt11 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15210433388651923701695439903124636732779083331921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50251033206728157108361 : Int) * (50251033206728157108361 : Int) * (15210433388651923701695439903124636732779083331921 : Int) = (2525166338343695932499397315245188653096106321 : Int) * 3900055562251892290558089 * 3900055562251892290558089 := rfl
  have hBridge15 : (q11EdgeS004G036082P00LogP1 * (q11EdgeS004G036082P00LogY ^ 2)) = N3.frac (2525166338343695932499397315245188653096106321) (15210433388651923701695439903124636732779083331921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15210433388651923701695439903124636732779083331921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15210433388651923701695439903124636732779083331921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2525166338343695932499397315245188653096106321 : Int) * 15210433388651923701695439903124636732779083331921 = (2525166338343695932499397315245188653096106321 : Int) * 15210433388651923701695439903124636732779083331921 := rfl
  have hBridge19 : (q11EdgeS004G036082P00LogP1 * (q11EdgeS004G036082P00LogY ^ 2)) = q11EdgeS004G036082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 1 q11EdgeS004G036082P00LogP1 q11EdgeS004G036082P00LogP2 q11EdgeS004G036082P00LogP1_exact hBridge19
theorem q11EdgeS004G036082P00LogP3_exact : (q11EdgeS004G036082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P00LogP3 := by
  have hBridge1 : q11EdgeS004G036082P00LogP3 = N3.frac (126892217520621213163853229251755423630911036757233884254527574049881) (59321535341673833621445697857782685355415520928052754948740356626718458969) := rfl
  have hBridge2 : q11EdgeS004G036082P00LogP2 = N3.frac (2525166338343695932499397315245188653096106321) (15210433388651923701695439903124636732779083331921) := rfl
  have hBridge3 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt4 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge8 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge10 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge9.trans hBridge8
  have hInt11 : (15210433388651923701695439903124636732779083331921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59321535341673833621445697857782685355415520928052754948740356626718458969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2525166338343695932499397315245188653096106321 : Int) * (50251033206728157108361 : Int) * (59321535341673833621445697857782685355415520928052754948740356626718458969 : Int) = (126892217520621213163853229251755423630911036757233884254527574049881 : Int) * 15210433388651923701695439903124636732779083331921 * 3900055562251892290558089 := rfl
  have hBridge15 : (q11EdgeS004G036082P00LogP2 * (q11EdgeS004G036082P00LogY ^ 2)) = N3.frac (126892217520621213163853229251755423630911036757233884254527574049881) (59321535341673833621445697857782685355415520928052754948740356626718458969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59321535341673833621445697857782685355415520928052754948740356626718458969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59321535341673833621445697857782685355415520928052754948740356626718458969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126892217520621213163853229251755423630911036757233884254527574049881 : Int) * 59321535341673833621445697857782685355415520928052754948740356626718458969 = (126892217520621213163853229251755423630911036757233884254527574049881 : Int) * 59321535341673833621445697857782685355415520928052754948740356626718458969 := rfl
  have hBridge19 : (q11EdgeS004G036082P00LogP2 * (q11EdgeS004G036082P00LogY ^ 2)) = q11EdgeS004G036082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 2 q11EdgeS004G036082P00LogP2 q11EdgeS004G036082P00LogP3 q11EdgeS004G036082P00LogP2_exact hBridge19
theorem q11EdgeS004G036082P00LogP4_exact : (q11EdgeS004G036082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P00LogP4 := by
  have hBridge1 : q11EdgeS004G036082P00LogP4 = N3.frac (6376465036304109042628123505506079482168077845073929226243813686930938997790787650936155041) (231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241) := rfl
  have hBridge2 : q11EdgeS004G036082P00LogP3 = N3.frac (126892217520621213163853229251755423630911036757233884254527574049881) (59321535341673833621445697857782685355415520928052754948740356626718458969) := rfl
  have hBridge3 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt4 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge8 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge10 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge9.trans hBridge8
  have hInt11 : (59321535341673833621445697857782685355415520928052754948740356626718458969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126892217520621213163853229251755423630911036757233884254527574049881 : Int) * (50251033206728157108361 : Int) * (231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241 : Int) = (6376465036304109042628123505506079482168077845073929226243813686930938997790787650936155041 : Int) * 59321535341673833621445697857782685355415520928052754948740356626718458969 * 3900055562251892290558089 := rfl
  have hBridge15 : (q11EdgeS004G036082P00LogP3 * (q11EdgeS004G036082P00LogY ^ 2)) = N3.frac (6376465036304109042628123505506079482168077845073929226243813686930938997790787650936155041) (231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6376465036304109042628123505506079482168077845073929226243813686930938997790787650936155041 : Int) * 231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241 = (6376465036304109042628123505506079482168077845073929226243813686930938997790787650936155041 : Int) * 231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241 := rfl
  have hBridge19 : (q11EdgeS004G036082P00LogP3 * (q11EdgeS004G036082P00LogY ^ 2)) = q11EdgeS004G036082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 3 q11EdgeS004G036082P00LogP3 q11EdgeS004G036082P00LogP4 q11EdgeS004G036082P00LogP3_exact hBridge19
theorem q11EdgeS004G036082P00LogP5_exact : (q11EdgeS004G036082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P00LogP5 := by
  have hBridge1 : q11EdgeS004G036082P00LogP5 = N3.frac (320423956280858847357750922711757650388928246163644280899522348687693965334585697565425291254405549935282133397801) (902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449) := rfl
  have hBridge2 : q11EdgeS004G036082P00LogP4 = N3.frac (6376465036304109042628123505506079482168077845073929226243813686930938997790787650936155041) (231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241) := rfl
  have hBridge3 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt4 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge8 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge10 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge9.trans hBridge8
  have hInt11 : (231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6376465036304109042628123505506079482168077845073929226243813686930938997790787650936155041 : Int) * (50251033206728157108361 : Int) * (902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449 : Int) = (320423956280858847357750922711757650388928246163644280899522348687693965334585697565425291254405549935282133397801 : Int) * 231357283870617242621818747132501205083688232224856709322686479099959958712825580282421127057550241 * 3900055562251892290558089 := rfl
  have hBridge15 : (q11EdgeS004G036082P00LogP4 * (q11EdgeS004G036082P00LogY ^ 2)) = N3.frac (320423956280858847357750922711757650388928246163644280899522348687693965334585697565425291254405549935282133397801) (902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320423956280858847357750922711757650388928246163644280899522348687693965334585697565425291254405549935282133397801 : Int) * 902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449 = (320423956280858847357750922711757650388928246163644280899522348687693965334585697565425291254405549935282133397801 : Int) * 902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449 := rfl
  have hBridge19 : (q11EdgeS004G036082P00LogP4 * (q11EdgeS004G036082P00LogY ^ 2)) = q11EdgeS004G036082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 4 q11EdgeS004G036082P00LogP4 q11EdgeS004G036082P00LogP5 q11EdgeS004G036082P00LogP4_exact hBridge19
theorem q11EdgeS004G036082P00LogP6_exact : (q11EdgeS004G036082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P00LogP6 := by
  have hBridge1 : q11EdgeS004G036082P00LogP6 = N3.frac (16101634867300649182228288640931296653480845164123652448190323504630031393000605189476201363740542841279537803994284687325655839876114161) (3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961) := rfl
  have hBridge2 : q11EdgeS004G036082P00LogP5 = N3.frac (320423956280858847357750922711757650388928246163644280899522348687693965334585697565425291254405549935282133397801) (902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449) := rfl
  have hBridge3 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hInt4 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge8 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge10 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge9.trans hBridge8
  have hInt11 : (902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320423956280858847357750922711757650388928246163644280899522348687693965334585697565425291254405549935282133397801 : Int) * (50251033206728157108361 : Int) * (3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961 : Int) = (16101634867300649182228288640931296653480845164123652448190323504630031393000605189476201363740542841279537803994284687325655839876114161 : Int) * 902306261827090781631795463465547310356045830307220379352082088863289493176960592459230688593107531219633858373963046449449 * 3900055562251892290558089 := rfl
  have hBridge15 : (q11EdgeS004G036082P00LogP5 * (q11EdgeS004G036082P00LogY ^ 2)) = N3.frac (16101634867300649182228288640931296653480845164123652448190323504630031393000605189476201363740542841279537803994284687325655839876114161) (3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16101634867300649182228288640931296653480845164123652448190323504630031393000605189476201363740542841279537803994284687325655839876114161 : Int) * 3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961 = (16101634867300649182228288640931296653480845164123652448190323504630031393000605189476201363740542841279537803994284687325655839876114161 : Int) * 3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961 := rfl
  have hBridge19 : (q11EdgeS004G036082P00LogP5 * (q11EdgeS004G036082P00LogY ^ 2)) = q11EdgeS004G036082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00LogY ^ 2) 5 q11EdgeS004G036082P00LogP5 q11EdgeS004G036082P00LogP6 q11EdgeS004G036082P00LogP5_exact hBridge19
def q11EdgeS004G036082P00LogPositive : QI := ⟨((1273553501891 : Rat) / 1099511627776), ((159194187737 : Rat) / 137438953472)⟩
theorem q11EdgeS004G036082P00LogPositive_exact : logPos q11EdgeS004G036082P00LogArgument q11EdgeS004G036082P00LogK = q11EdgeS004G036082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G036082P00LogArgument q11EdgeS004G036082P00LogK q11EdgeS004G036082P00LogDown q11EdgeS004G036082P00LogUp q11EdgeS004G036082P00LogY q11EdgeS004G036082P00LogH0 q11EdgeS004G036082P00LogP6 q11EdgeS004G036082P00LogPositive
    q11EdgeS004G036082P00LogDown_exact q11EdgeS004G036082P00LogUp_exact q11EdgeS004G036082P00LogY_exact q11EdgeS004G036082P00LogH0_exact q11EdgeS004G036082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P00LogDown = N3.frac (875344205507) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G036082P00LogUp = N3.frac (218836051377) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G036082P00LogY = N3.frac (-224167422269) (1974855833283) := rfl
  have hBridge7 : q11EdgeS004G036082P00LogH0 = N3.frac (16613883254458396504440408740850903498725159486728315287395405462553282141435733854244120257159024477437737492795646408063548) (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565) := rfl
  have hBridge8 : q11EdgeS004G036082P00LogP6 = N3.frac (16101634867300649182228288640931296653480845164123652448190323504630031393000605189476201363740542841279537803994284687325655839876114161) (3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (875344205507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875344205506 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G036082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1974855833283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1974855833282 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-224167422269 : Int) * 1 < (0 : Int) * 1974855833283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224167422268 rfl
  have hBridge16 : q11EdgeS004G036082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G036082P00LogY) = N3.frac (224167422269) (1974855833283) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-224167422269) (1974855833283))
  have hInt18 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-224167422269 : Int) * (16613883254458396504440408740850903498725159486728315287395405462553282141435733854244120257159024477437737492795646408063548 : Int) * (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 : Int) = (-3724291383030043346103526639757283074968892329835797554308533949494650864711120732830240603496983910317892363703495013681194451102350412 : Int) * 1974855833283 * 16542281466829997663249583496868367356527506888965706954788171629160307374910944195085895957540304739026620736855989184906565 := rfl
  have hBridge22 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0) = N3.frac (-3724291383030043346103526639757283074968892329835797554308533949494650864711120732830240603496983910317892363703495013681194451102350412) (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3724291383030043346103526639757283074968892329835797554308533949494650864711120732830240603496983910317892363703495013681194451102350412 : Int) * (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 : Int) = (-7448582766060086692207053279514566149937784659671595108617067898989301729422241465660481206993967820635784727406990027362388902204700824 : Int) * 1 * 32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) = N3.frac (-7448582766060086692207053279514566149937784659671595108617067898989301729422241465660481206993967820635784727406990027362388902204700824) (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6949605667604065527845859783953700237764250570501982687304805019710226678135453412883047654167329668536322885330284462413031810924744509869115126392298583170963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (224167422269 : Int) * (16101634867300649182228288640931296653480845164123652448190323504630031393000605189476201363740542841279537803994284687325655839876114161 : Int) * (6949605667604065527845859783953700237764250570501982687304805019710226678135453412883047654167329668536322885330284462413031810924744509869115126392298583170963 : Int) = (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309 : Int) * 1974855833283 * 3519044555293457676258544013715117746462291887335531941682170113231841433404947837136346254120588091870196002976293709825825392816932740478136542961 := rfl
  have hBridge32 : ((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) = N3.frac (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309) (6949605667604065527845859783953700237764250570501982687304805019710226678135453412883047654167329668536322885330284462413031810924744509869115126392298583170963) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1974855833283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-224167422269 : Int) * (-224167422269 : Int) * (3900055562251892290558089 : Int) = (50251033206728157108361 : Int) * 1974855833283 * 1974855833283 := rfl
  have hBridge37 : (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) = N3.frac (50251033206728157108361) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G036082P00LogY ^ 2) = (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogY) := pow_two q11EdgeS004G036082P00LogY
  have hBridge39 : (q11EdgeS004G036082P00LogY ^ 2) = N3.frac (50251033206728157108361) (3900055562251892290558089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3900055562251892290558089 - (50251033206728157108361 : Int) * 1) * (3900055562251892290558089 : Int) = (3849804529045164133449728 : Int) * 1 * 3900055562251892290558089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2)) = N3.frac (3849804529045164133449728) (3900055562251892290558089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6949605667604065527845859783953700237764250570501982687304805019710226678135453412883047654167329668536322885330284462413031810924744509869115126392298583170963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3900055562251892290558089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6860062106082394373959070336553174344501350028573129903903938897706406477253357049668901803682271322555865086727628880326903669368495921068248094296779601739776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3849804529045164133449728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309 : Int) * 3900055562251892290558089 * (6860062106082394373959070336553174344501350028573129903903938897706406477253357049668901803682271322555865086727628880326903669368495921068248094296779601739776 : Int) = (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309 : Int) * 6949605667604065527845859783953700237764250570501982687304805019710226678135453412883047654167329668536322885330284462413031810924744509869115126392298583170963 * (3849804529045164133449728 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))) = N3.frac (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309) (6860062106082394373959070336553174344501350028573129903903938897706406477253357049668901803682271322555865086727628880326903669368495921068248094296779601739776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6860062106082394373959070336553174344501350028573129903903938897706406477253357049668901803682271322555865086727628880326903669368495921068248094296779601739776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309 : Int) * (3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888 : Int) = (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309 : Int) * 1 * 6860062106082394373959070336553174344501350028573129903903938897706406477253357049668901803682271322555865086727628880326903669368495921068248094296779601739776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2)))) = N3.frac (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309) (3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G036082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G036082P00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G036082P00LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G036082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((218836051377 : Int) * 1099511627776 - (875344205507 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G036082P00LogUp - q11EdgeS004G036082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (875344205507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (875344205507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (875344205507 : Int) = (1 : Int) * 1099511627776 * (875344205507 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G036082P00LogUp - q11EdgeS004G036082P00LogDown) / q11EdgeS004G036082P00LogDown) = N3.frac (1) (875344205507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7448582766060086692207053279514566149937784659671595108617067898989301729422241465660481206993967820635784727406990027362388902204700824 : Int) * 3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888 - (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309 : Int) * 32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895) * (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) = (-43013381501817337438812106001486351563958415639218188128336835139615693393384913165503245125327864302495448528507639515171382902239780250765260260424257497085803 : Int) * 32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 * 3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) = N3.frac (-43013381501817337438812106001486351563958415639218188128336835139615693393384913165503245125327864302495448528507639515171382902239780250765260260424257497085803) (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G036082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-43013381501817337438812106001486351563958415639218188128336835139615693393384913165503245125327864302495448528507639515171382902239780250765260260424257497085803 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840) * (17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 : Int) = (20839063396408551065675114240928220123952216055535073993303210617961549082240073370141270743996454711670927146533052400644439873229050300346155401085993040357215799760647746181 : Int) * 188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) + ((q11EdgeS004G036082P00LogK : Rat) * L2.lo)) = N3.frac (20839063396408551065675114240928220123952216055535073993303210617961549082240073370141270743996454711670927146533052400644439873229050300346155401085993040357215799760647746181) (17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7448582766060086692207053279514566149937784659671595108617067898989301729422241465660481206993967820635784727406990027362388902204700824 : Int) * 3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888 + (3609461982519438405410398310128862094338547186609113407684075893942116223893492954481864386031699932456395195177135770366330924974874731775737651309 : Int) * 32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895) * (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) = (-43013381501420296620734967776891207749844240808840947937809832664770445045051280380874960900334859220031961535937436043701897967499483849018024039928926355441813 : Int) * 32668621050578482559757699042310664636838885566518894166209383089457398482468162986302668774988899702448170945603341991327890389572202895 * 3430031053041197186979535168276587172250675014286564951951969448853203238626678524834450901841135661277932543363814440163451834684247960534124047148389800869888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) = N3.frac (-43013381501420296620734967776891207749844240808840947937809832664770445045051280380874960900334859220031961535937436043701897967499483849018024039928926355441813) (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (875344205507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-43013381501420296620734967776891207749844240808840947937809832664770445045051280380874960900334859220031961535937436043701897967499483849018024039928926355441813 : Int) * 875344205507 + (1 : Int) * 188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840) * (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) = (-43013381501204779448483854697376892460647284917814136960024050777267154950473275948694571847835862496812355458008416100769852529279620596790104202440744817772693 : Int) * 188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 * 875344205507 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) + ((q11EdgeS004G036082P00LogUp - q11EdgeS004G036082P00LogDown) / q11EdgeS004G036082P00LogDown)) = N3.frac (-43013381501204779448483854697376892460647284917814136960024050777267154950473275948694571847835862496812355458008416100769852529279620596790104202440744817772693) (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G036082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-43013381501204779448483854697376892460647284917814136960024050777267154950473275948694571847835862496812355458008416100769852529279620596790104202440744817772693 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840) * (17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 : Int) = (20839063396466969147979644834794948982316214429512208293273871649104743336888887939250474619894905223928968782971588886043886642250101634955486127690338357718271521538213023099 : Int) * 188651707917265845283874434255212294473787125785761072357358319686926178124467318865894799601262461370286289885009794208989850907633637829376822593161439047843840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) + ((q11EdgeS004G036082P00LogUp - q11EdgeS004G036082P00LogDown) / q11EdgeS004G036082P00LogDown)) + ((q11EdgeS004G036082P00LogK : Rat) * L2.hi)) = N3.frac (20839063396466969147979644834794948982316214429512208293273871649104743336888887939250474619894905223928968782971588886043886642250101634955486127690338357718271521538213023099) (17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1273553501891 : Int) * 17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 ≤ (20839063396408551065675114240928220123952216055535073993303210617961549082240073370141270743996454711670927146533052400644439873229050300346155401085993040357215799760647746181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9171258500218092884155056227694567900105135322969976944412331262095625631505132092096868864086992002248471529447772552437184221808718661883028973225419158135474591616997523456 rfl
  have hInt115 : (20839063396408551065675114240928220123952216055535073993303210617961549082240073370141270743996454711670927146533052400644439873229050300346155401085993040357215799760647746181 : Int) * 1099511627776 < ((1273553501891 : Int)+1) * 17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8819970358468911709109946428785486428220815851361790362617232611855921812310797212588227838609089289931235986746551388697254379459442904791854162871672425864525408383002476543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) + ((q11EdgeS004G036082P00LogK : Rat) * L2.lo))) = N3.frac (1273553501891) 1099511627776 := root129_rdn_cert (1273553501891 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1273553501896 : Int)-1) * 17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 < (20839063396466969147979644834794948982316214429512208293273871649104743336888887939250474619894905223928968782971588886043886642250101634955486127690338357718271521538213023099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1437703831676849113094054670008355074217463790146687111278220839378597966286214765910099262323067860047687901382251364099472743898544641860045435294742183624844413823377997823 rfl
  have hInt119 : (20839063396466969147979644834794948982316214429512208293273871649104743336888887939250474619894905223928968782971588886043886642250101634955486127690338357718271521538213023099 : Int) * 1099511627776 ≤ (1273553501896 : Int) * 17991228858687004593265002656480054328325951174331767307029563873951547443815929304685096702696081292179707516194323941134438601268161566674883136097091584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16553525027010155480170947986471699254108487384185080195751343034572949477529714538774997440373013432132019614812072577034965857369616924814837700802349400375155586176622002176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) + ((q11EdgeS004G036082P00LogUp - q11EdgeS004G036082P00LogDown) / q11EdgeS004G036082P00LogDown)) + ((q11EdgeS004G036082P00LogK : Rat) * L2.hi))) = N3.frac (1273553501896) 1099511627776 := root129_rup_cert (1273553501896 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G036082P00LogPositive.lo = N3.frac (1273553501891) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G036082P00LogPositive.hi = N3.frac (159194187737) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1273553501891 : Int) * 1099511627776 = (1273553501891 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) + ((q11EdgeS004G036082P00LogK : Rat) * L2.lo))) = q11EdgeS004G036082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1273553501896 : Int) * 137438953472 = (159194187737 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G036082P00LogY * q11EdgeS004G036082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G036082P00LogY) * q11EdgeS004G036082P00LogP6) / ((1 : Rat) - (q11EdgeS004G036082P00LogY ^ 2))))) + ((q11EdgeS004G036082P00LogUp - q11EdgeS004G036082P00LogDown) / q11EdgeS004G036082P00LogDown)) + ((q11EdgeS004G036082P00LogK : Rat) * L2.hi))) = q11EdgeS004G036082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G036082P00LogValue : QI := ⟨((1273553501891 : Rat) / 1099511627776), ((159194187737 : Rat) / 137438953472)⟩
theorem q11EdgeS004G036082P00LogValue_exact : logI q11EdgeS004G036082P00LogArgument = q11EdgeS004G036082P00LogValue := by
  refine q11LogI082_exact q11EdgeS004G036082P00LogArgument q11EdgeS004G036082P00LogK q11EdgeS004G036082P00LogPositive q11EdgeS004G036082P00LogValue q11EdgeS004G036082P00LogK_exact q11EdgeS004G036082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P00LogArgument = N3.frac (543091550969288158165674201981649) (170543047946233714585129506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (170543047946233714585129506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 170543047946233714585129506249999 rfl
  have hInt7 : (0 : Int) * 170543047946233714585129506250000 < (543091550969288158165674201981649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 543091550969288158165674201981648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G036082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P00LogPositive.lo = N3.frac (1273553501891) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G036082P00LogPositive.hi = N3.frac (159194187737) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G036082P00LogValue.lo = N3.frac (1273553501891) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G036082P00LogValue.hi = N3.frac (159194187737) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1273553501891 : Int) * 1099511627776 = (1273553501891 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G036082P00LogPositive.lo = q11EdgeS004G036082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159194187737 : Int) * 137438953472 = (159194187737 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G036082P00LogPositive.hi = q11EdgeS004G036082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G036082P00AtanMagnitude : Rat := ((19155340472924343 : Rat) / 13272696875000000)
def q11EdgeS004G036082P00AtanReduced : Rat := ((13272696875000000 : Rat) / 19155340472924343)
def q11EdgeS004G036082P00AtanRatio : Rat := ((-4375233918773029 : Rat) / 116439452516697372)
def q11EdgeS004G036082P00AtanDown : Rat := ((-5164294043 : Rat) / 137438953472)
def q11EdgeS004G036082P00AtanUp : Rat := ((-41314352343 : Rat) / 1099511627776)
def q11EdgeS004G036082P00AtanIndex : Nat := 3
theorem q11EdgeS004G036082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G036082P00AtanArgument = q11EdgeS004G036082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G036082P00AtanArgument = N3.frac (19155340472924343) (13272696875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt5 : (0 : Int) * 13272696875000000 ≤ (19155340472924343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19155340472924343 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G036082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082P00AtanMagnitude = N3.frac (19155340472924343) (13272696875000000) := rfl
  have hInt8 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19155340472924343 : Int) * 13272696875000000 = (19155340472924343 : Int) * 13272696875000000 := rfl
  have hBridge11 : q11EdgeS004G036082P00AtanArgument = q11EdgeS004G036082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G036082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082P00AtanMagnitude = q11EdgeS004G036082P00AtanReduced := by
  have hBridge1 : q11EdgeS004G036082P00AtanMagnitude = N3.frac (19155340472924343) (13272696875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt5 : (1 : Int) * 13272696875000000 < (19155340472924343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5882643597924342 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13272696875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19155340472924343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19155340472924343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13272696875000000 * (19155340472924343 : Int) = (13272696875000000 : Int) * 1 * (19155340472924343 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G036082P00AtanMagnitude) = N3.frac (13272696875000000) (19155340472924343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G036082P00AtanReduced = N3.frac (13272696875000000) (19155340472924343) := rfl
  have hInt14 : (19155340472924343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19155340472924343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13272696875000000 : Int) * 19155340472924343 = (13272696875000000 : Int) * 19155340472924343 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G036082P00AtanMagnitude) = q11EdgeS004G036082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G036082P00AtanIndex_exact : atIdx q11EdgeS004G036082P00AtanReduced = q11EdgeS004G036082P00AtanIndex := by
  have hBridge1 : q11EdgeS004G036082P00AtanReduced = N3.frac (13272696875000000) (19155340472924343) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19155340472924343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19155340472924342 rfl
  have hInt12 : (1 : Int) * 19155340472924343 ≤ (13272696875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87026234527075657 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (19155340472924343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19155340472924342 rfl
  have hInt24 : (3 : Int) * 19155340472924343 ≤ (13272696875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48715553581226971 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (19155340472924343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19155340472924342 rfl
  have hInt36 : (5 : Int) * 19155340472924343 ≤ (13272696875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10404872635378285 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G036082P00AtanIndex]
theorem q11EdgeS004G036082P00AtanRatio_exact : (q11EdgeS004G036082P00AtanReduced - (q11EdgeS004G036082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082P00AtanReduced * ((q11EdgeS004G036082P00AtanIndex : Rat) / 4)) = q11EdgeS004G036082P00AtanRatio := by
  have hBridge1 : q11EdgeS004G036082P00AtanReduced = N3.frac (13272696875000000) (19155340472924343) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G036082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G036082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G036082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G036082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19155340472924343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76621361891697372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13272696875000000 : Int) * 4 - (3 : Int) * 19155340472924343) * (76621361891697372 : Int) = (-4375233918773029 : Int) * 19155340472924343 * 4 := rfl
  have hBridge16 : (q11EdgeS004G036082P00AtanReduced - ((q11EdgeS004G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4375233918773029) (76621361891697372) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19155340472924343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6385113490974781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13272696875000000 : Int) * (3 : Int) * (6385113490974781 : Int) = (3318174218750000 : Int) * 19155340472924343 * 4 := rfl
  have hBridge22 : (q11EdgeS004G036082P00AtanReduced * ((q11EdgeS004G036082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3318174218750000) (6385113490974781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6385113490974781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6385113490974781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6385113490974781 + (3318174218750000 : Int) * 1) * (6385113490974781 : Int) = (9703287709724781 : Int) * 1 * 6385113490974781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G036082P00AtanReduced * ((q11EdgeS004G036082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9703287709724781) (6385113490974781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (76621361891697372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6385113490974781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116439452516697372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9703287709724781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4375233918773029 : Int) * 6385113490974781 * (116439452516697372 : Int) = (-4375233918773029 : Int) * 76621361891697372 * (9703287709724781 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G036082P00AtanReduced - ((q11EdgeS004G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P00AtanReduced * ((q11EdgeS004G036082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4375233918773029) (116439452516697372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G036082P00AtanRatio = N3.frac (-4375233918773029) (116439452516697372) := rfl
  have hInt35 : (116439452516697372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (116439452516697372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4375233918773029 : Int) * 116439452516697372 = (-4375233918773029 : Int) * 116439452516697372 := rfl
  have hBridge38 : ((q11EdgeS004G036082P00AtanReduced - ((q11EdgeS004G036082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082P00AtanReduced * ((q11EdgeS004G036082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082P00AtanDown_exact : rdn q11EdgeS004G036082P00AtanRatio = q11EdgeS004G036082P00AtanDown := by
  have hBridge1 : q11EdgeS004G036082P00AtanRatio = N3.frac (-4375233918773029) (116439452516697372) := rfl
  have hInt2 : 0 < (116439452516697372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-41314352344 : Int) * 116439452516697372 ≤ (-4375233918773029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86392289550786464 rfl
  have hInt4 : (-4375233918773029 : Int) * 1099511627776 < ((-41314352344 : Int)+1) * 116439452516697372 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30047162965910907 rfl
  have hBridge5 : (rdn q11EdgeS004G036082P00AtanRatio) = N3.frac (-41314352344) 1099511627776 := root129_rdn_cert (-41314352344 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41314352344 : Int) * 137438953472 = (-5164294043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G036082P00AtanRatio) = q11EdgeS004G036082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G036082P00AtanUp_exact : rup q11EdgeS004G036082P00AtanRatio = q11EdgeS004G036082P00AtanUp := by
  have hBridge1 : q11EdgeS004G036082P00AtanRatio = N3.frac (-4375233918773029) (116439452516697372) := rfl
  have hInt2 : 0 < (116439452516697372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-41314352343 : Int)-1) * 116439452516697372 < (-4375233918773029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86392289550786463 rfl
  have hInt4 : (-4375233918773029 : Int) * 1099511627776 ≤ (-41314352343 : Int) * 116439452516697372 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30047162965910908 rfl
  have hBridge5 : (rup q11EdgeS004G036082P00AtanRatio) = N3.frac (-41314352343) 1099511627776 := root129_rup_cert (-41314352343 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G036082P00AtanUp = N3.frac (-41314352343) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-41314352343 : Int) * 1099511627776 = (-41314352343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G036082P00AtanRatio) = q11EdgeS004G036082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G036082P00AtanH0 : Rat := ((8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS004G036082P00AtanH1 : Rat := ((146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS004G036082P00AtanH2 : Rat := ((4666105432605957435860838990519803190120429206633665622337582796682797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS004G036082P00AtanH3 : Rat := ((35285634084610911419929951767416291833116304975 : Rat) / (693 * 2 ^ 148))
def q11EdgeS004G036082P00AtanH4 : Rat := ((207544095849601301829983 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G036082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082P00AtanP1 : Rat := ((26669932962565285849 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G036082P00AtanP2 : Rat := ((711285324227726364838714057567079650801 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G036082P00AtanP3 : Rat := ((18969931914409976100315768425088559329077081097415666815049 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G036082P00AtanP4 : Rat := ((505926812461741818447153169602564904541909029359237433580479349666584099941601 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G036082P00AtanP5 : Rat := ((13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G036082P00AtanP6 : Rat := ((359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G036082P00AtanH6_exact : hsum (-q11EdgeS004G036082P00AtanDown ^ 2) 6 0 = q11EdgeS004G036082P00AtanH6 := by
  have hBridge1 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge8 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (-26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G036082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G036082P00AtanH5_exact : hsum (-q11EdgeS004G036082P00AtanDown ^ 2) 5 1 = q11EdgeS004G036082P00AtanH5 := by
  have hBridge1 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge8 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (-26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-26669932962565285849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH6)) = q11EdgeS004G036082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P00AtanDown ^ 2) 5 0 q11EdgeS004G036082P00AtanH6 q11EdgeS004G036082P00AtanH5 q11EdgeS004G036082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f9e48d331c41e990 : q11EdgeS004G036082P00AtanH4 = N3.frac (207544095849601301829983) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanH4_exact : hsum (-q11EdgeS004G036082P00AtanDown ^ 2) 4 2 = q11EdgeS004G036082P00AtanH4 := by
  have hBridge1 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge8 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (-26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P00AtanH4 = N3.frac (207544095849601301829983) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f9e48d331c41e990
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-26669932962565285849 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-26669932962565285849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH5) = N3.frac (-26669932962565285849) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-26669932962565285849 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207544095849601301829983 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH5)) = N3.frac (207544095849601301829983) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207544095849601301829983 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207544095849601301829983 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH5)) = q11EdgeS004G036082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P00AtanDown ^ 2) 4 1 q11EdgeS004G036082P00AtanH5 q11EdgeS004G036082P00AtanH4 q11EdgeS004G036082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4e34d9d7dc09fbdb : q11EdgeS004G036082P00AtanH3 = N3.frac (35285634084610911419929951767416291833116304975) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanH3_exact : hsum (-q11EdgeS004G036082P00AtanDown ^ 2) 3 3 = q11EdgeS004G036082P00AtanH3 := by
  have hBridge1 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge8 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (-26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P00AtanH3 = N3.frac (35285634084610911419929951767416291833116304975) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4e34d9d7dc09fbdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P00AtanH4 = N3.frac (207544095849601301829983) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_f9e48d331c41e990
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-26669932962565285849 : Int) * (207544095849601301829983 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-5535187123085090894660853779816113193810567 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH4) = N3.frac (-5535187123085090894660853779816113193810567) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-5535187123085090894660853779816113193810567 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35285634084610911419929951767416291833116304975 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH4)) = N3.frac (35285634084610911419929951767416291833116304975) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35285634084610911419929951767416291833116304975 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35285634084610911419929951767416291833116304975 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH4)) = q11EdgeS004G036082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P00AtanDown ^ 2) 3 2 q11EdgeS004G036082P00AtanH4 q11EdgeS004G036082P00AtanH3 q11EdgeS004G036082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e896afcbb487bc3 : q11EdgeS004G036082P00AtanH2 = N3.frac (4666105432605957435860838990519803190120429206633665622337582796682797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanH2_exact : hsum (-q11EdgeS004G036082P00AtanDown ^ 2) 2 4 = q11EdgeS004G036082P00AtanH2 := by
  have hBridge1 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge8 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (-26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P00AtanH2 = N3.frac (4666105432605957435860838990519803190120429206633665622337582796682797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2e896afcbb487bc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P00AtanH3 = N3.frac (35285634084610911419929951767416291833116304975) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_4e34d9d7dc09fbdb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-26669932962565285849 : Int) * (35285634084610911419929951767416291833116304975 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-941065495578181713044274661269564817441212914297712002723535798775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH3) = N3.frac (-941065495578181713044274661269564817441212914297712002723535798775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-941065495578181713044274661269564817441212914297712002723535798775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4666105432605957435860838990519803190120429206633665622337582796682797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH3)) = N3.frac (4666105432605957435860838990519803190120429206633665622337582796682797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4666105432605957435860838990519803190120429206633665622337582796682797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4666105432605957435860838990519803190120429206633665622337582796682797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH3)) = q11EdgeS004G036082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P00AtanDown ^ 2) 2 3 q11EdgeS004G036082P00AtanH3 q11EdgeS004G036082P00AtanH2 q11EdgeS004G036082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e1683316f07aa784 : q11EdgeS004G036082P00AtanH1 = N3.frac (146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanH1_exact : hsum (-q11EdgeS004G036082P00AtanDown ^ 2) 1 5 = q11EdgeS004G036082P00AtanH1 := by
  have hBridge1 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge8 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (-26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P00AtanH1 = N3.frac (146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e1683316f07aa784
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P00AtanH2 = N3.frac (4666105432605957435860838990519803190120429206633665622337582796682797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_2e896afcbb487bc3
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26669932962565285849 : Int) * (4666105432605957435860838990519803190120429206633665622337582796682797 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-124444719083862577147228161569827362028553877545226843076383651023959885824485343285839653 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH2) = N3.frac (-124444719083862577147228161569827362028553877545226843076383651023959885824485343285839653) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-124444719083862577147228161569827362028553877545226843076383651023959885824485343285839653 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH2)) = N3.frac (146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH2)) = q11EdgeS004G036082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P00AtanDown ^ 2) 1 4 q11EdgeS004G036082P00AtanH2 q11EdgeS004G036082P00AtanH1 q11EdgeS004G036082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a69059cfd3de2572 : q11EdgeS004G036082P00AtanH0 = N3.frac (8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanH0_exact : hsum (-q11EdgeS004G036082P00AtanDown ^ 2) 0 6 = q11EdgeS004G036082P00AtanH0 := by
  have hBridge1 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge8 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (-26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082P00AtanH0 = N3.frac (8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a69059cfd3de2572
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G036082P00AtanH1 = N3.frac (146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_e1683316f07aa784
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26669932962565285849 : Int) * (146924089822561851775356194970482158638874320790214546249720005036745440190841383134328158427 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-3918455626153645170801229539270005123667125839603833568909475826269225975608401096923047919446428344855013199523 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH1) = N3.frac (-3918455626153645170801229539270005123667125839603833568909475826269225975608401096923047919446428344855013199523) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-3918455626153645170801229539270005123667125839603833568909475826269225975608401096923047919446428344855013199523 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH1)) = N3.frac (8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G036082P00AtanDown ^ 2)) * q11EdgeS004G036082P00AtanH1)) = q11EdgeS004G036082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G036082P00AtanDown ^ 2) 0 5 q11EdgeS004G036082P00AtanH1 q11EdgeS004G036082P00AtanH0 q11EdgeS004G036082P00AtanH1_exact hBridge33
theorem q11EdgeS004G036082P00AtanP0_exact : (q11EdgeS004G036082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082P00AtanP0 := by
  have hBridge1 : q11EdgeS004G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_246b66dc3beb7f7c : q11EdgeS004G036082P00AtanP1 = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanP1_exact : (q11EdgeS004G036082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082P00AtanP1 := by
  have hBridge1 : q11EdgeS004G036082P00AtanP1 = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_246b66dc3beb7f7c
  have hBridge2 : q11EdgeS004G036082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge10 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (26669932962565285849 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P00AtanP0 * (q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26669932962565285849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (26669932962565285849 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P00AtanP0 * (q11EdgeS004G036082P00AtanDown ^ 2)) = q11EdgeS004G036082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00AtanDown ^ 2) 0 q11EdgeS004G036082P00AtanP0 q11EdgeS004G036082P00AtanP1 q11EdgeS004G036082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d83d7b13f09baee0 : q11EdgeS004G036082P00AtanP2 = N3.frac (711285324227726364838714057567079650801) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanP2_exact : (q11EdgeS004G036082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082P00AtanP2 := by
  have hBridge1 : q11EdgeS004G036082P00AtanP2 = N3.frac (711285324227726364838714057567079650801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d83d7b13f09baee0
  have hBridge2 : q11EdgeS004G036082P00AtanP1 = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_246b66dc3beb7f7c
  have hBridge3 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge10 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26669932962565285849 : Int) * (26669932962565285849 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (711285324227726364838714057567079650801 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P00AtanP1 * (q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (711285324227726364838714057567079650801) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (711285324227726364838714057567079650801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (711285324227726364838714057567079650801 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P00AtanP1 * (q11EdgeS004G036082P00AtanDown ^ 2)) = q11EdgeS004G036082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00AtanDown ^ 2) 1 q11EdgeS004G036082P00AtanP1 q11EdgeS004G036082P00AtanP2 q11EdgeS004G036082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_263ba9b697a73595 : q11EdgeS004G036082P00AtanP3 = N3.frac (18969931914409976100315768425088559329077081097415666815049) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanP3_exact : (q11EdgeS004G036082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082P00AtanP3 := by
  have hBridge1 : q11EdgeS004G036082P00AtanP3 = N3.frac (18969931914409976100315768425088559329077081097415666815049) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_263ba9b697a73595
  have hBridge2 : q11EdgeS004G036082P00AtanP2 = N3.frac (711285324227726364838714057567079650801) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_d83d7b13f09baee0
  have hBridge3 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge10 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (711285324227726364838714057567079650801 : Int) * (26669932962565285849 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (18969931914409976100315768425088559329077081097415666815049 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P00AtanP2 * (q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (18969931914409976100315768425088559329077081097415666815049) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18969931914409976100315768425088559329077081097415666815049 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (18969931914409976100315768425088559329077081097415666815049 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P00AtanP2 * (q11EdgeS004G036082P00AtanDown ^ 2)) = q11EdgeS004G036082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00AtanDown ^ 2) 2 q11EdgeS004G036082P00AtanP2 q11EdgeS004G036082P00AtanP3 q11EdgeS004G036082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3989cc835e3ecab1 : q11EdgeS004G036082P00AtanP4 = N3.frac (505926812461741818447153169602564904541909029359237433580479349666584099941601) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanP4_exact : (q11EdgeS004G036082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082P00AtanP4 := by
  have hBridge1 : q11EdgeS004G036082P00AtanP4 = N3.frac (505926812461741818447153169602564904541909029359237433580479349666584099941601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3989cc835e3ecab1
  have hBridge2 : q11EdgeS004G036082P00AtanP3 = N3.frac (18969931914409976100315768425088559329077081097415666815049) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_263ba9b697a73595
  have hBridge3 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge10 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18969931914409976100315768425088559329077081097415666815049 : Int) * (26669932962565285849 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (505926812461741818447153169602564904541909029359237433580479349666584099941601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P00AtanP3 * (q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (505926812461741818447153169602564904541909029359237433580479349666584099941601) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505926812461741818447153169602564904541909029359237433580479349666584099941601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (505926812461741818447153169602564904541909029359237433580479349666584099941601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P00AtanP3 * (q11EdgeS004G036082P00AtanDown ^ 2)) = q11EdgeS004G036082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00AtanDown ^ 2) 3 q11EdgeS004G036082P00AtanP3 q11EdgeS004G036082P00AtanP4 q11EdgeS004G036082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c5612e52c9e683e9 : q11EdgeS004G036082P00AtanP5 = N3.frac (13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanP5_exact : (q11EdgeS004G036082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082P00AtanP5 := by
  have hBridge1 : q11EdgeS004G036082P00AtanP5 = N3.frac (13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c5612e52c9e683e9
  have hBridge2 : q11EdgeS004G036082P00AtanP4 = N3.frac (505926812461741818447153169602564904541909029359237433580479349666584099941601) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3989cc835e3ecab1
  have hBridge3 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge10 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505926812461741818447153169602564904541909029359237433580479349666584099941601 : Int) * (26669932962565285849 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P00AtanP4 * (q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P00AtanP4 * (q11EdgeS004G036082P00AtanDown ^ 2)) = q11EdgeS004G036082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00AtanDown ^ 2) 4 q11EdgeS004G036082P00AtanP4 q11EdgeS004G036082P00AtanP5 q11EdgeS004G036082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4941ea3044ff7cc8 : q11EdgeS004G036082P00AtanP6 = N3.frac (359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanP6_exact : (q11EdgeS004G036082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082P00AtanP6 := by
  have hBridge1 : q11EdgeS004G036082P00AtanP6 = N3.frac (359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4941ea3044ff7cc8
  have hBridge2 : q11EdgeS004G036082P00AtanP5 = N3.frac (13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_c5612e52c9e683e9
  have hBridge3 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5164294043 : Int) * (-5164294043 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (26669932962565285849 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G036082P00AtanDown ^ 2) = (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanDown) := pow_two q11EdgeS004G036082P00AtanDown
  have hBridge10 : (q11EdgeS004G036082P00AtanDown ^ 2) = N3.frac (26669932962565285849) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13493034172318993755451849476905925028498470027154929170774414346067277375980849644817550771704249 : Int) * (26669932962565285849 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G036082P00AtanP5 * (q11EdgeS004G036082P00AtanDown ^ 2)) = N3.frac (359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082P00AtanP5 * (q11EdgeS004G036082P00AtanDown ^ 2)) = q11EdgeS004G036082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082P00AtanDown ^ 2) 5 q11EdgeS004G036082P00AtanP5 q11EdgeS004G036082P00AtanP6 q11EdgeS004G036082P00AtanP5_exact hBridge19
def q11EdgeS004G036082P00AtanSeries : QI := ⟨((-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067 : Rat) / (45045 * 2 ^ 481)), ((-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS004G036082P00AtanShifted : QI := ⟨((16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893 : Rat) / (4295825958251953125 * 2 ^ 481)), ((16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G036082P00AtanPositive : QI := ⟨((25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893 : Rat) / (4295825958251953125 * 2 ^ 481)), ((25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS004G036082P00AtanValue : QI := ⟨((66304174971 : Rat) / 68719476736), ((530433399769 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6d22e74014f98b38 : q11EdgeS004G036082P00AtanSeries.lo = N3.frac (-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b5b21907a4f2b10 : q11EdgeS004G036082P00AtanSeries.hi = N3.frac (-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanSeries_exact : atser q11EdgeS004G036082P00AtanRatio = q11EdgeS004G036082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G036082P00AtanRatio q11EdgeS004G036082P00AtanDown q11EdgeS004G036082P00AtanUp q11EdgeS004G036082P00AtanH0 q11EdgeS004G036082P00AtanP6 q11EdgeS004G036082P00AtanSeries
    q11EdgeS004G036082P00AtanDown_exact q11EdgeS004G036082P00AtanUp_exact q11EdgeS004G036082P00AtanH0_exact q11EdgeS004G036082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P00AtanDown = N3.frac (-5164294043) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G036082P00AtanUp = N3.frac (-41314352343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G036082P00AtanH0 = N3.frac (8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_a69059cfd3de2572
  have hBridge7 : q11EdgeS004G036082P00AtanP6 = N3.frac (359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_4941ea3044ff7cc8
  have hInt8 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5164294043 : Int) * 1 < (0 : Int) * 137438953472 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5164294042 rfl
  have hBridge11 : q11EdgeS004G036082P00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-5164294043 : Int) * (8329086394868650460697538244764784061929634666894940398879872057725453548575040693663235190189454493004935391244637 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-43013851252652517341629502382203450267204555395411830008775367140313711890379293792767633340803371879644973010604553214797391 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanH0) = N3.frac (-43013851252652517341629502382203450267204555395411830008775367140313711890379293792767633340803371879644973010604553214797391) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G036082P00AtanDown) = N3.frac (5164294043) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5164294043) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5164294043 : Int) * (359858316837350140814882802251872084800825106866653387396913207425261436760362949725685416601595724958638979572872401 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1858414161967133932115510421412489993134891940876296483879650153694301005579163599786265681047594106698165703595783624883407243 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G036082P00AtanDown) * q11EdgeS004G036082P00AtanP6) = N3.frac (1858414161967133932115510421412489993134891940876296483879650153694301005579163599786265681047594106698165703595783624883407243) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1858414161967133932115510421412489993134891940876296483879650153694301005579163599786265681047594106698165703595783624883407243 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1858414161967133932115510421412489993134891940876296483879650153694301005579163599786265681047594106698165703595783624883407243 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G036082P00AtanDown) * q11EdgeS004G036082P00AtanP6) / (13 : Rat)) = N3.frac (1858414161967133932115510421412489993134891940876296483879650153694301005579163599786265681047594106698165703595783624883407243) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-43013851252652517341629502382203450267204555395411830008775367140313711890379293792767633340803371879644973010604553214797391 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1858414161967133932115510421412489993134891940876296483879650153694301005579163599786265681047594106698165703595783624883407243 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanH0) - (((-q11EdgeS004G036082P00AtanDown) * q11EdgeS004G036082P00AtanP6) / (13 : Rat))) = N3.frac (-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-43013851252652517341629502382203450267204555395411830008775367140313711890379293792767633340803371879644973010604553214797391 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1858414161967133932115510421412489993134891940876296483879650153694301005579163599786265681047594106698165703595783624883407243 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-10562612811642671063840459702991304911916526624028510391637327242365248956179824720142835960227184186694087244832655105328178368412849969826983794077 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanH0) + (((-q11EdgeS004G036082P00AtanDown) * q11EdgeS004G036082P00AtanP6) / (13 : Rat))) = N3.frac (-10562612811642671063840459702991304911916526624028510391637327242365248956179824720142835960227184186694087244832655105328178368412849969826983794077) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-41314352343 : Int) * 137438953472 - (-5164294043 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge44 : (q11EdgeS004G036082P00AtanUp - q11EdgeS004G036082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-10562612811642671063840459702991304911916526624028510391637327242365248956179824720142835960227184186694087244832655105328178368412849969826983794077 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanH0) + (((-q11EdgeS004G036082P00AtanDown) * q11EdgeS004G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P00AtanUp - q11EdgeS004G036082P00AtanDown)) = N3.frac (-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G036082P00AtanSeries.lo = N3.frac (-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d22e74014f98b38
  have hBridge53 : q11EdgeS004G036082P00AtanSeries.hi = N3.frac (-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b5b21907a4f2b10
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanH0) - (((-q11EdgeS004G036082P00AtanDown) * q11EdgeS004G036082P00AtanP6) / (13 : Rat))) = q11EdgeS004G036082P00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G036082P00AtanDown * q11EdgeS004G036082P00AtanH0) + (((-q11EdgeS004G036082P00AtanDown) * q11EdgeS004G036082P00AtanP6) / (13 : Rat))) + (q11EdgeS004G036082P00AtanUp - q11EdgeS004G036082P00AtanDown)) = q11EdgeS004G036082P00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9fdf45fbd96610ab : q11EdgeS004G036082P00AtanShifted.lo = N3.frac (16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7c7abfe473e3e6e : q11EdgeS004G036082P00AtanShifted.hi = N3.frac (16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanShifted_exact : atanS q11EdgeS004G036082P00AtanReduced = q11EdgeS004G036082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G036082P00AtanReduced q11EdgeS004G036082P00AtanRatio q11EdgeS004G036082P00AtanIndex q11EdgeS004G036082P00AtanSeries q11EdgeS004G036082P00AtanShifted
    q11EdgeS004G036082P00AtanIndex_exact q11EdgeS004G036082P00AtanRatio_exact q11EdgeS004G036082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082P00AtanSeries.lo = N3.frac (-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6d22e74014f98b38
  have hBridge9 : q11EdgeS004G036082P00AtanSeries.hi = N3.frac (-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2b5b21907a4f2b10
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-10562612811642671076719269845423543061477013844417066044062128392637983589465800285244341928890787933212908414492482264746466694331630490268995988067 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G036082P00AtanSeries.lo) = N3.frac (16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-10562612811386886295591275231235099514054689403325699648729825351541969846632231776915742136350400781386263183811682075751973212279911953183538894237 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G036082P00AtanSeries.hi) = N3.frac (16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G036082P00AtanShifted.lo = N3.frac (16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9fdf45fbd96610ab
  have hBridge21 : q11EdgeS004G036082P00AtanShifted.hi = N3.frac (16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d7c7abfe473e3e6e
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G036082P00AtanSeries.lo) = q11EdgeS004G036082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G036082P00AtanSeries.hi) = q11EdgeS004G036082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G036082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_dfbae96956af4355 : q11EdgeS004G036082P00AtanPositive.lo = N3.frac (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b7ac7356410dc29 : q11EdgeS004G036082P00AtanPositive.hi = N3.frac (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G036082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082P00AtanPositive_exact : atanP q11EdgeS004G036082P00AtanMagnitude = q11EdgeS004G036082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082P00AtanMagnitude q11EdgeS004G036082P00AtanReduced q11EdgeS004G036082P00AtanShifted q11EdgeS004G036082P00AtanPositive
    q11EdgeS004G036082P00AtanReduced_exact q11EdgeS004G036082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P00AtanMagnitude = N3.frac (19155340472924343) (13272696875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt7 : (1 : Int) * 13272696875000000 < (19155340472924343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5882643597924342 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G036082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G036082P00AtanShifted.lo = N3.frac (16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_9fdf45fbd96610ab
  have hBridge24 : q11EdgeS004G036082P00AtanShifted.hi = N3.frac (16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d7c7abfe473e3e6e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (16251999128591874229618687829410348825295744926566249456640605230509324177314283080624122409241791298471932404394139975223457867655024252838619489467325323381661427 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082P00AtanShifted.hi) = N3.frac (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) - (16251999128567480691962930598548073578909456041876591029610309453401255616350226115862269235748343056614090568656359387008938148504819970102593869773669633987354893 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082P00AtanShifted.lo) = N3.frac (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G036082P00AtanPositive.lo = N3.frac (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dfbae96956af4355
  have hBridge46 : q11EdgeS004G036082P00AtanPositive.hi = N3.frac (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0b7ac7356410dc29
  have hInt47 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G036082P00AtanShifted.hi) = q11EdgeS004G036082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G036082P00AtanShifted.lo) = q11EdgeS004G036082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G036082P00AtanValue_exact : atanI q11EdgeS004G036082P00AtanArgument = q11EdgeS004G036082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G036082P00AtanArgument q11EdgeS004G036082P00AtanMagnitude q11EdgeS004G036082P00AtanPositive q11EdgeS004G036082P00AtanValue
    q11EdgeS004G036082P00AtanMagnitude_exact q11EdgeS004G036082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P00AtanArgument = N3.frac (19155340472924343) (13272696875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13272696875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13272696874999999 rfl
  have hInt7 : (0 : Int) * 13272696875000000 ≤ (19155340472924343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19155340472924343 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G036082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082P00AtanPositive.lo = N3.frac (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_dfbae96956af4355
  have hBridge10 : q11EdgeS004G036082P00AtanPositive.hi = N3.frac (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0b7ac7356410dc29
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1060866799536 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8049549712251407853952091572014646081616884142159196145356444670483504092610013487570946393340163756160604002893992997044171755192658555864710810653690956211027968 rfl
  have hInt13 : (25878292890801102369524622016457782656923856556248667938599626053228446457637713923127855395435157266933316889291803681396160719955091276052243156715424388322074893 : Int) * 1099511627776 < ((1060866799536 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18771427202914277811671391554822736471950163613338474121834626886814177711119299858971257207065528504752177543195896782680989618799029373598073189346309043788972031 rfl
  have hBridge14 : (rdn q11EdgeS004G036082P00AtanPositive.lo) = N3.frac (1060866799536) 1099511627776 := root129_rdn_cert (1060866799536 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1060866799538 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8049551239632386164272799205061346714550941895776394397006567884460847118866101978169920993972388006467319664947131784736424133825225973721823846758311186527158271 rfl
  have hInt17 : (25878292890825495907314484131895886331638262856572513278397757069114003369937726245676196977947252075523869743031612730915244346835745007686894583279038517363695347 : Int) * 1099511627776 ≤ (1060866799538 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18771425675533299501350683921776035839016105859721275870184503672836834684863211368372282606433304254445461881142757994988737240166461955740960153241688813472841728 rfl
  have hBridge18 : (rup q11EdgeS004G036082P00AtanPositive.hi) = N3.frac (1060866799538) 1099511627776 := root129_rup_cert (1060866799538 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G036082P00AtanValue.lo = N3.frac (66304174971) (68719476736) := rfl
  have hBridge20 : q11EdgeS004G036082P00AtanValue.hi = N3.frac (530433399769) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1060866799536 : Int) * 68719476736 = (66304174971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G036082P00AtanPositive.lo) = q11EdgeS004G036082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1060866799538 : Int) * 549755813888 = (530433399769 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G036082P00AtanPositive.hi) = q11EdgeS004G036082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G036082P00 : EV := ⟨⟨((399466589831 : Rat) / 1099511627776), ((199733294919 : Rat) / 549755813888)⟩, ⟨((1273553501891 : Rat) / 2199023255552), ((159194187737 : Rat) / 274877906944)⟩, ⟨((66304174971 : Rat) / 68719476736), ((530433399769 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G036082P00AtU_exact : edge q11EdgeS004G036082P00U q11EdgeS004G036082Y = q11EdgeS004G036082P00 := by
  refine q11Edge082_exact q11EdgeS004G036082P00U q11EdgeS004G036082Y q11EdgeS004G036082P00LogArgument q11EdgeS004G036082P00AtanArgument q11EdgeS004G036082P00LogValue q11EdgeS004G036082P00AtanValue q11EdgeS004G036082P00
    q11EdgeS004G036082P00LogArgument_exact q11EdgeS004G036082P00AtanArgument_exact q11EdgeS004G036082P00LogValue_exact q11EdgeS004G036082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G036082P00U = N3.frac (19155340472924343) (13059213144222500) := rfl
  have hBridge5 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := rfl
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
  have hInt17 : 0 < (13059213144222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13059213144222499 rfl
  have hInt18 : (0 : Int) * 13059213144222500 ≤ (19155340472924343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19155340472924343 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G036082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt22 : (0 : Int) * 5223685257689 ≤ (5309078750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5309078750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G036082P00LogValue.lo = N3.frac (1273553501891) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G036082P00LogValue.hi = N3.frac (159194187737) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1273553501891 : Int) * (2199023255552 : Int) = (1273553501891 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.lo) = N3.frac (1273553501891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159194187737 : Int) * (274877906944 : Int) = (159194187737 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.hi) = N3.frac (159194187737) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G036082P00AtanValue.lo = N3.frac (66304174971) (68719476736) := rfl
  have hBridge37 : q11EdgeS004G036082P00AtanValue.hi = N3.frac (530433399769) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1273553501891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-925469753661 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.lo) - (1 : Rat)) = N3.frac (-925469753661) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19155340472924343 : Int) * (-925469753661 : Int) * (28717513403355632049848320000 : Int) = (-17727688228769874956500269723 : Int) * 13059213144222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.lo) - (1 : Rat))) = N3.frac (-17727688228769874956500269723) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (22435557346371587538944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5309078750000 : Int) * (66304174971 : Int) * (22435557346371587538944 : Int) = (22000880398426122890625 : Int) * 5223685257689 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS004G036082Y * q11EdgeS004G036082P00AtanValue.lo) = N3.frac (22000880398426122890625) (22435557346371587538944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (22435557346371587538944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (28717513403355632049848320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-17727688228769874956500269723 : Int) * 22435557346371587538944 + (22000880398426122890625 : Int) * 28717513403355632049848320000) * (28717513403355632049848320000 : Int) = (10433438681215562343499730277 : Int) * 28717513403355632049848320000 * 22435557346371587538944 := rfl
  have hBridge57 : ((q11EdgeS004G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P00AtanValue.lo)) = N3.frac (10433438681215562343499730277) (28717513403355632049848320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159194187737 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-115683719207 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.hi) - (1 : Rat)) = N3.frac (-115683719207) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13059213144222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19155340472924343 : Int) * (-115683719207 : Int) * (3589689175419454006231040000 : Int) = (-2215961028584262281766956001 : Int) * 13059213144222500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2215961028584262281766956001) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5309078750000 : Int) * (530433399769 : Int) * (179484458770972700311552 : Int) = (176007043187740800546875 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G036082Y * q11EdgeS004G036082P00AtanValue.hi) = N3.frac (176007043187740800546875) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3589689175419454006231040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2215961028584262281766956001 : Int) * 179484458770972700311552 + (176007043187740800546875 : Int) * 3589689175419454006231040000) * (3589689175419454006231040000 : Int) = (1304179835170553729170543999 : Int) * 3589689175419454006231040000 * 179484458770972700311552 := rfl
  have hBridge77 : ((q11EdgeS004G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P00AtanValue.hi)) = N3.frac (1304179835170553729170543999) (3589689175419454006231040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (28717513403355632049848320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (399466589831 : Int) * 28717513403355632049848320000 ≤ (10433438681215562343499730277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19896579564081098276787453952 rfl
  have hInt80 : (10433438681215562343499730277 : Int) * 1099511627776 < ((399466589831 : Int)+1) * 28717513403355632049848320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8820933839274533773060866047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P00AtanValue.lo))) = N3.frac (399466589831) 1099511627776 := root129_rdn_cert (399466589831 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3589689175419454006231040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((399466589838 : Int)-1) * 3589689175419454006231040000 < (1304179835170553729170543999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1409129405990588713978036223 rfl
  have hInt84 : (1304179835170553729170543999 : Int) * 1099511627776 ≤ (399466589838 : Int) * 3589689175419454006231040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2180559769428865292253003776 rfl
  have hBridge85 : (rup ((q11EdgeS004G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P00AtanValue.hi))) = N3.frac (399466589838) 1099511627776 := root129_rup_cert (399466589838 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G036082P00.g.lo = N3.frac (399466589831) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (399466589831 : Int) * 1099511627776 = (399466589831 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P00AtanValue.lo))) = q11EdgeS004G036082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G036082P00.g.hi = N3.frac (199733294919) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (399466589838 : Int) * 549755813888 = (199733294919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G036082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G036082Y * q11EdgeS004G036082P00AtanValue.hi))) = q11EdgeS004G036082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G036082P00.l.lo = N3.frac (1273553501891) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1273553501891 : Int) * 2199023255552 = (1273553501891 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.lo) = q11EdgeS004G036082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G036082P00.l.hi = N3.frac (159194187737) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159194187737 : Int) * 274877906944 = (159194187737 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G036082P00LogValue.hi) = q11EdgeS004G036082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G036082P00.a.lo = N3.frac (66304174971) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (66304174971 : Int) * 68719476736 = (66304174971 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS004G036082P00AtanValue.lo = q11EdgeS004G036082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G036082P00.a.hi = N3.frac (530433399769) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (530433399769 : Int) * 549755813888 = (530433399769 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G036082P00AtanValue.hi = q11EdgeS004G036082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G036082P00_exact : edge (q11EdgeS004G036082X - pinnedEdge 0) q11EdgeS004G036082Y = q11EdgeS004G036082P00 := by
  rw [q11EdgeS004G036082P00U_exact]
  exact q11EdgeS004G036082P00AtU_exact

end Li2Lean.P0.Q11Data
end
