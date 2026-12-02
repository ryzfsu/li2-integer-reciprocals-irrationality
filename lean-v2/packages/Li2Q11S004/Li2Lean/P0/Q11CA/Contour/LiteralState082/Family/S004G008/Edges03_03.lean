/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G008.Coordinates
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
def q11EdgeS004G008082P03U : Rat := ((33368766707564807751 : Rat) / 21368455937093901250)
def q11EdgeS004G008082P03LogArgument : Rat := ((1301648256715020803619890355959589678001 : Rat) / 456610909135523597415117259944751562500)
def q11EdgeS004G008082P03AtanArgument : Rat := ((33368766707564807751 : Rat) / 13717640654687500000)
theorem q11EdgeS004G008082P03U_exact : q11EdgeS004G008082X - pinnedEdge 3 = q11EdgeS004G008082P03U := by
  have hBridge1 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85473823748375605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21368455937093901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186896206672993984129 : Int) * 32 - (20 : Int) * 85473823748375605000) * (21368455937093901250 : Int) = (33368766707564807751 : Int) * 85473823748375605000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G008082X - pinnedEdge 3) = N3.frac (33368766707564807751) (21368455937093901250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082P03U = N3.frac (33368766707564807751) (21368455937093901250) := rfl
  have hInt9 : (21368455937093901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21368455937093901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33368766707564807751 : Int) * 21368455937093901250 = (33368766707564807751 : Int) * 21368455937093901250 := rfl
  have hBridge12 : (q11EdgeS004G008082X - pinnedEdge 3) = q11EdgeS004G008082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G008082P03LogArgument_exact : q11EdgeS004G008082P03U ^ 2 + q11EdgeS004G008082Y ^ 2 = q11EdgeS004G008082P03LogArgument := by
  have hBridge1 : q11EdgeS004G008082P03U = N3.frac (33368766707564807751) (21368455937093901250) := rfl
  have hInt2 : (21368455937093901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (21368455937093901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (456610909135523597415117259944751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33368766707564807751 : Int) * (33368766707564807751 : Int) * (456610909135523597415117259944751562500 : Int) = (1113474591583885500004167699709589678001 : Int) * 21368455937093901250 * 21368455937093901250 := rfl
  have hBridge6 : (q11EdgeS004G008082P03U * q11EdgeS004G008082P03U) = N3.frac (1113474591583885500004167699709589678001) (456610909135523597415117259944751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03U ^ 2) = (q11EdgeS004G008082P03U * q11EdgeS004G008082P03U) := pow_two q11EdgeS004G008082P03U
  have hBridge8 : (q11EdgeS004G008082P03U ^ 2) = N3.frac (1113474591583885500004167699709589678001) (456610909135523597415117259944751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt10 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10974112523750000 : Int) * (10974112523750000 : Int) * (292230981846735102345675046364641 : Int) = (120431145683926594314062500000000 : Int) * 17094764749675121 * 17094764749675121 := rfl
  have hBridge14 : (q11EdgeS004G008082Y * q11EdgeS004G008082Y) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G008082Y ^ 2) = (q11EdgeS004G008082Y * q11EdgeS004G008082Y) := pow_two q11EdgeS004G008082Y
  have hBridge16 : (q11EdgeS004G008082Y ^ 2) = N3.frac (120431145683926594314062500000000) (292230981846735102345675046364641) := hBridge15.trans hBridge14
  have hInt17 : (456610909135523597415117259944751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (292230981846735102345675046364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (456610909135523597415117259944751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1113474591583885500004167699709589678001 : Int) * 292230981846735102345675046364641 + (120431145683926594314062500000000 : Int) * 456610909135523597415117259944751562500) * (456610909135523597415117259944751562500 : Int) = (1301648256715020803619890355959589678001 : Int) * 456610909135523597415117259944751562500 * 292230981846735102345675046364641 := rfl
  have hBridge21 : ((q11EdgeS004G008082P03U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = N3.frac (1301648256715020803619890355959589678001) (456610909135523597415117259944751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G008082P03LogArgument = N3.frac (1301648256715020803619890355959589678001) (456610909135523597415117259944751562500) := rfl
  have hInt23 : (456610909135523597415117259944751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (456610909135523597415117259944751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1301648256715020803619890355959589678001 : Int) * 456610909135523597415117259944751562500 = (1301648256715020803619890355959589678001 : Int) * 456610909135523597415117259944751562500 := rfl
  have hBridge26 : ((q11EdgeS004G008082P03U ^ 2) + (q11EdgeS004G008082Y ^ 2)) = q11EdgeS004G008082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G008082P03AtanArgument_exact : q11EdgeS004G008082P03U / q11EdgeS004G008082Y = q11EdgeS004G008082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G008082P03U = N3.frac (33368766707564807751) (21368455937093901250) := rfl
  have hBridge2 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
  have hInt3 : (21368455937093901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (13717640654687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10974112523750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33368766707564807751 : Int) * 17094764749675121 * (13717640654687500000 : Int) = (33368766707564807751 : Int) * 21368455937093901250 * (10974112523750000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G008082P03U / q11EdgeS004G008082Y) = N3.frac (33368766707564807751) (13717640654687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G008082P03AtanArgument = N3.frac (33368766707564807751) (13717640654687500000) := rfl
  have hInt10 : (13717640654687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (13717640654687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33368766707564807751 : Int) * 13717640654687500000 = (33368766707564807751 : Int) * 13717640654687500000 := rfl
  have hBridge13 : (q11EdgeS004G008082P03U / q11EdgeS004G008082Y) = q11EdgeS004G008082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G008082P03LogK : Int := 2
def q11EdgeS004G008082P03LogDown : Rat := ((783586947277 : Rat) / 1099511627776)
def q11EdgeS004G008082P03LogUp : Rat := ((391793473639 : Rat) / 549755813888)
def q11EdgeS004G008082P03LogY : Rat := ((-315924680499 : Rat) / 1883098575053)
theorem q11EdgeS004G008082P03LogK_exact : logRed q11EdgeS004G008082P03LogArgument = q11EdgeS004G008082P03LogK := by
  have hBridge1 : q11EdgeS004G008082P03LogArgument = N3.frac (1301648256715020803619890355959589678001) (456610909135523597415117259944751562500) := rfl
  have hInt2 : (456610909135523597415117259944751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3666957721493913045680194018663490499 : Int) * 1301648256715020803619890355959589678001 + (10453296296987000738465077610357124085 : Int) * 456610909135523597415117259944751562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G008082P03LogArgument.num = (1301648256715020803619890355959589678001 : Int) ∧ q11EdgeS004G008082P03LogArgument.den = (456610909135523597415117259944751562500 : Nat) := N3.canonical hInt2 (-3666957721493913045680194018663490499) (10453296296987000738465077610357124085) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1301648256715020803619890355959589678001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1301648256715020803619890355959589678001 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1301648256715020803619890355959589678001 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 456610909135523597415117259944751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (456610909135523597415117259944751562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 456610909135523597415117259944751562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (456610909135523597415117259944751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (913221818271047194830234519889503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1301648256715020803619890355959589678001 : Int) * 1 * (913221818271047194830234519889503125000 : Int) = (1301648256715020803619890355959589678001 : Int) * 456610909135523597415117259944751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G008082P03LogArgument / pow2z (1 : Int)) = N3.frac (1301648256715020803619890355959589678001) (913221818271047194830234519889503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (913221818271047194830234519889503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 913221818271047194830234519889503124999 rfl
  have hInt41 : (4 : Int) * 913221818271047194830234519889503125000 < (1301648256715020803619890355959589678001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252057497060873631538732988320756534002 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G008082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G008082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G008082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1301648256715020803619890355959589678001 : Int) - (Nat.log2 456610909135523597415117259944751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G008082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G008082P03LogDown_exact : rdn (q11EdgeS004G008082P03LogArgument / pow2z q11EdgeS004G008082P03LogK) = q11EdgeS004G008082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogArgument = N3.frac (1301648256715020803619890355959589678001) (456610909135523597415117259944751562500) := rfl
  have hInt10 : (456610909135523597415117259944751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1301648256715020803619890355959589678001 : Int) * 1 * (1826443636542094389660469039779006250000 : Int) = (1301648256715020803619890355959589678001 : Int) * 456610909135523597415117259944751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P03LogArgument / pow2z q11EdgeS004G008082P03LogK) = N3.frac (1301648256715020803619890355959589678001) (1826443636542094389660469039779006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1826443636542094389660469039779006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (783586947277 : Int) * 1826443636542094389660469039779006250000 ≤ (1301648256715020803619890355959589678001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1002979235773831047369523185723726505776 rfl
  have hInt18 : (1301648256715020803619890355959589678001 : Int) * 1099511627776 < ((783586947277 : Int)+1) * 1826443636542094389660469039779006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 823464400768263342290945854055279744223 rfl
  have hBridge19 : (rdn (q11EdgeS004G008082P03LogArgument / pow2z q11EdgeS004G008082P03LogK)) = N3.frac (783586947277) 1099511627776 := root129_rdn_cert (783586947277 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P03LogDown = N3.frac (783586947277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (783586947277 : Int) * 1099511627776 = (783586947277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G008082P03LogArgument / pow2z q11EdgeS004G008082P03LogK)) = q11EdgeS004G008082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P03LogUp_exact : rup (q11EdgeS004G008082P03LogArgument / pow2z q11EdgeS004G008082P03LogK) = q11EdgeS004G008082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G008082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G008082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G008082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogArgument = N3.frac (1301648256715020803619890355959589678001) (456610909135523597415117259944751562500) := rfl
  have hInt10 : (456610909135523597415117259944751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1826443636542094389660469039779006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1301648256715020803619890355959589678001 : Int) * 1 * (1826443636542094389660469039779006250000 : Int) = (1301648256715020803619890355959589678001 : Int) * 456610909135523597415117259944751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P03LogArgument / pow2z q11EdgeS004G008082P03LogK) = N3.frac (1301648256715020803619890355959589678001) (1826443636542094389660469039779006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1826443636542094389660469039779006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((783586947278 : Int)-1) * 1826443636542094389660469039779006250000 < (1301648256715020803619890355959589678001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002979235773831047369523185723726505775 rfl
  have hInt18 : (1301648256715020803619890355959589678001 : Int) * 1099511627776 ≤ (783586947278 : Int) * 1826443636542094389660469039779006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 823464400768263342290945854055279744224 rfl
  have hBridge19 : (rup (q11EdgeS004G008082P03LogArgument / pow2z q11EdgeS004G008082P03LogK)) = N3.frac (783586947278) 1099511627776 := root129_rup_cert (783586947278 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G008082P03LogUp = N3.frac (391793473639) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (783586947278 : Int) * 549755813888 = (391793473639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G008082P03LogArgument / pow2z q11EdgeS004G008082P03LogK)) = q11EdgeS004G008082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G008082P03LogY_exact : logCoordinate q11EdgeS004G008082P03LogDown = q11EdgeS004G008082P03LogY := by
  have hBridge1 : q11EdgeS004G008082P03LogDown = N3.frac (783586947277) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((783586947277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-315924680499 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G008082P03LogDown - (1 : Rat)) = N3.frac (-315924680499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((783586947277 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1883098575053 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G008082P03LogDown + (1 : Rat)) = N3.frac (1883098575053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-315924680499 : Int) * 1099511627776 * (1883098575053 : Int) = (-315924680499 : Int) * 1099511627776 * (1883098575053 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G008082P03LogDown - (1 : Rat)) / (q11EdgeS004G008082P03LogDown + (1 : Rat))) = N3.frac (-315924680499) (1883098575053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G008082P03LogDown = ((q11EdgeS004G008082P03LogDown - (1 : Rat)) / (q11EdgeS004G008082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G008082P03LogDown = N3.frac (-315924680499) (1883098575053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt23 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-315924680499 : Int) * 1883098575053 = (-315924680499 : Int) * 1883098575053 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G008082P03LogDown = q11EdgeS004G008082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G008082P03LogH0 : Rat := ((217929709368470150845450087074349097170570816649378511422390042736299816537893407717472522323915362165454769794230880007106668 : Rat) / 215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865)
def q11EdgeS004G008082P03LogH1 : Rat := ((61925057089316139723673603758635599903668149585571417194179878191193732202792920994644055543125897409 : Rat) / 182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955)
def q11EdgeS004G008082P03LogH2 : Rat := ((3504010165711324897760218239461546019305234469492780134736795825617890195808 : Rat) / 17167183839902008048327662299118496128840985469190506623991635114901571284665)
def q11EdgeS004G008082P03LogH3 : Rat := ((141417746563365917475352174825032362222263108212775 : Rat) / 968239830218081000309207163585449345712836842267037)
def q11EdgeS004G008082P03LogH4 : Rat := ((39904938310768586891481908 : Rat) / 351059964093297268321328091)
def q11EdgeS004G008082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P03LogP1 : Rat := ((99808403748395230889001 : Rat) / 3546060243366639073952809)
def q11EdgeS004G008082P03LogP2 : Rat := ((9961717458802675175790341768207116520782778001 : Rat) / 12574543249585467536483209916694147346919958990481)
def q11EdgeS004G008082P03LogP3 : Rat := ((994263118155615139054998670102888766523006660669264119189745655667001 : Rat) / 44590087895849371554097824153554535399586975244650666555822428869874211129)
def q11EdgeS004G008082P03LogP4 : Rat := ((99235814729014028388192020518100900069679592366302249352355486621704854447612094438849556001 : Rat) / 158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361)
def q11EdgeS004G008082P03LogP5 : Rat := ((9904568262774378414600689603970580159757245539238711341296628854808728088269717808046169018845010369997969364445001 : Rat) / 560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049)
def q11EdgeS004G008082P03LogP6 : Rat := ((988559148124526710753869173947809704009454455464699866862184916084230692094702579863638520226673304096174609637428977118738108706200334001 : Rat) / 1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641)
theorem q11EdgeS004G008082P03LogH6_exact : hsum (q11EdgeS004G008082P03LogY ^ 2) 6 0 = q11EdgeS004G008082P03LogH6 := by
  have hBridge1 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt2 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge6 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge8 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G008082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G008082P03LogH5_exact : hsum (q11EdgeS004G008082P03LogY ^ 2) 5 1 = q11EdgeS004G008082P03LogH5 := by
  have hBridge1 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt2 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge6 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge8 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99808403748395230889001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3546060243366639073952809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH6)) = q11EdgeS004G008082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 5 0 q11EdgeS004G008082P03LogH6 q11EdgeS004G008082P03LogH5 q11EdgeS004G008082P03LogH6_exact hBridge32
theorem q11EdgeS004G008082P03LogH4_exact : hsum (q11EdgeS004G008082P03LogY ^ 2) 4 2 = q11EdgeS004G008082P03LogH4 := by
  have hBridge1 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt2 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge6 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge8 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogH4 = N3.frac (39904938310768586891481908) (351059964093297268321328091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39006662677033029813480899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99808403748395230889001 : Int) * (1 : Int) * (39006662677033029813480899 : Int) = (99808403748395230889001 : Int) * 3546060243366639073952809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH5) = N3.frac (99808403748395230889001) (39006662677033029813480899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39006662677033029813480899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (351059964093297268321328091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39006662677033029813480899 + (99808403748395230889001 : Int) * 9) * (351059964093297268321328091 : Int) = (39904938310768586891481908 : Int) * 9 * 39006662677033029813480899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH5)) = N3.frac (39904938310768586891481908) (351059964093297268321328091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (351059964093297268321328091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (351059964093297268321328091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39904938310768586891481908 : Int) * 351059964093297268321328091 = (39904938310768586891481908 : Int) * 351059964093297268321328091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH5)) = q11EdgeS004G008082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 4 1 q11EdgeS004G008082P03LogH5 q11EdgeS004G008082P03LogH4 q11EdgeS004G008082P03LogH5_exact hBridge32
theorem q11EdgeS004G008082P03LogH3_exact : hsum (q11EdgeS004G008082P03LogY ^ 2) 3 3 = q11EdgeS004G008082P03LogH3 := by
  have hBridge1 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt2 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge6 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge8 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogH3 = N3.frac (141417746563365917475352174825032362222263108212775) (968239830218081000309207163585449345712836842267037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P03LogH4 = N3.frac (39904938310768586891481908) (351059964093297268321328091) := rfl
  have hInt19 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (351059964093297268321328091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (138319975745440142901315309083635620816119548895291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99808403748395230889001 : Int) * (39904938310768586891481908 : Int) * (138319975745440142901315309083635620816119548895291 : Int) = (442538688275110653433837963056677343734794188212 : Int) * 3546060243366639073952809 * 351059964093297268321328091 := rfl
  have hBridge23 : ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH4) = N3.frac (442538688275110653433837963056677343734794188212) (138319975745440142901315309083635620816119548895291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (138319975745440142901315309083635620816119548895291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (968239830218081000309207163585449345712836842267037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 138319975745440142901315309083635620816119548895291 + (442538688275110653433837963056677343734794188212 : Int) * 7) * (968239830218081000309207163585449345712836842267037 : Int) = (141417746563365917475352174825032362222263108212775 : Int) * 7 * 138319975745440142901315309083635620816119548895291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH4)) = N3.frac (141417746563365917475352174825032362222263108212775) (968239830218081000309207163585449345712836842267037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (968239830218081000309207163585449345712836842267037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (968239830218081000309207163585449345712836842267037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141417746563365917475352174825032362222263108212775 : Int) * 968239830218081000309207163585449345712836842267037 = (141417746563365917475352174825032362222263108212775 : Int) * 968239830218081000309207163585449345712836842267037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH4)) = q11EdgeS004G008082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 3 2 q11EdgeS004G008082P03LogH4 q11EdgeS004G008082P03LogH3 q11EdgeS004G008082P03LogH4_exact hBridge32
theorem q11EdgeS004G008082P03LogH2_exact : hsum (q11EdgeS004G008082P03LogY ^ 2) 2 4 = q11EdgeS004G008082P03LogH2 := by
  have hBridge1 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt2 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge6 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge8 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogH2 = N3.frac (3504010165711324897760218239461546019305234469492780134736795825617890195808) (17167183839902008048327662299118496128840985469190506623991635114901571284665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P03LogH3 = N3.frac (141417746563365917475352174825032362222263108212775) (968239830218081000309207163585449345712836842267037) := rfl
  have hInt19 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (968239830218081000309207163585449345712836842267037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3433436767980401609665532459823699225768197093838101324798327022980314256933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99808403748395230889001 : Int) * (141417746563365917475352174825032362222263108212775 : Int) * (3433436767980401609665532459823699225768197093838101324798327022980314256933 : Int) = (14114679546184657618937155927569358707407475130935761987693760527515187775 : Int) * 3546060243366639073952809 * 968239830218081000309207163585449345712836842267037 := rfl
  have hBridge23 : ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH3) = N3.frac (14114679546184657618937155927569358707407475130935761987693760527515187775) (3433436767980401609665532459823699225768197093838101324798327022980314256933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3433436767980401609665532459823699225768197093838101324798327022980314256933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17167183839902008048327662299118496128840985469190506623991635114901571284665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3433436767980401609665532459823699225768197093838101324798327022980314256933 + (14114679546184657618937155927569358707407475130935761987693760527515187775 : Int) * 5) * (17167183839902008048327662299118496128840985469190506623991635114901571284665 : Int) = (3504010165711324897760218239461546019305234469492780134736795825617890195808 : Int) * 5 * 3433436767980401609665532459823699225768197093838101324798327022980314256933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH3)) = N3.frac (3504010165711324897760218239461546019305234469492780134736795825617890195808) (17167183839902008048327662299118496128840985469190506623991635114901571284665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17167183839902008048327662299118496128840985469190506623991635114901571284665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17167183839902008048327662299118496128840985469190506623991635114901571284665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3504010165711324897760218239461546019305234469492780134736795825617890195808 : Int) * 17167183839902008048327662299118496128840985469190506623991635114901571284665 = (3504010165711324897760218239461546019305234469492780134736795825617890195808 : Int) * 17167183839902008048327662299118496128840985469190506623991635114901571284665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH3)) = q11EdgeS004G008082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 2 3 q11EdgeS004G008082P03LogH3 q11EdgeS004G008082P03LogH2 q11EdgeS004G008082P03LogH3_exact hBridge32
theorem q11EdgeS004G008082P03LogH1_exact : hsum (q11EdgeS004G008082P03LogY ^ 2) 1 5 = q11EdgeS004G008082P03LogH1 := by
  have hBridge1 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt2 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge6 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge8 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogH1 = N3.frac (61925057089316139723673603758635599903668149585571417194179878191193732202792920994644055543125897409) (182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P03LogH2 = N3.frac (3504010165711324897760218239461546019305234469492780134736795825617890195808) (17167183839902008048327662299118496128840985469190506623991635114901571284665) := rfl
  have hInt19 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17167183839902008048327662299118496128840985469190506623991635114901571284665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60875868105242748141480045825024658760557309966630299587220215178449788874961598517842245949715373985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99808403748395230889001 : Int) * (3504010165711324897760218239461546019305234469492780134736795825617890195808 : Int) * (60875868105242748141480045825024658760557309966630299587220215178449788874961598517842245949715373985 : Int) = (349729661357797194064519311203647047703613206313705868986554337581314442610440825600603197803507808 : Int) * 3546060243366639073952809 * 17167183839902008048327662299118496128840985469190506623991635114901571284665 := rfl
  have hBridge23 : ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH2) = N3.frac (349729661357797194064519311203647047703613206313705868986554337581314442610440825600603197803507808) (60875868105242748141480045825024658760557309966630299587220215178449788874961598517842245949715373985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60875868105242748141480045825024658760557309966630299587220215178449788874961598517842245949715373985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60875868105242748141480045825024658760557309966630299587220215178449788874961598517842245949715373985 + (349729661357797194064519311203647047703613206313705868986554337581314442610440825600603197803507808 : Int) * 3) * (182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955 : Int) = (61925057089316139723673603758635599903668149585571417194179878191193732202792920994644055543125897409 : Int) * 3 * 60875868105242748141480045825024658760557309966630299587220215178449788874961598517842245949715373985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH2)) = N3.frac (61925057089316139723673603758635599903668149585571417194179878191193732202792920994644055543125897409) (182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61925057089316139723673603758635599903668149585571417194179878191193732202792920994644055543125897409 : Int) * 182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955 = (61925057089316139723673603758635599903668149585571417194179878191193732202792920994644055543125897409 : Int) * 182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH2)) = q11EdgeS004G008082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 1 4 q11EdgeS004G008082P03LogH2 q11EdgeS004G008082P03LogH1 q11EdgeS004G008082P03LogH2_exact hBridge32
theorem q11EdgeS004G008082P03LogH0_exact : hsum (q11EdgeS004G008082P03LogY ^ 2) 0 6 = q11EdgeS004G008082P03LogH0 := by
  have hBridge1 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt2 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge6 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge8 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G008082P03LogH0 = N3.frac (217929709368470150845450087074349097170570816649378511422390042736299816537893407717472522323915362165454769794230880007106668) (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G008082P03LogH1 = N3.frac (61925057089316139723673603758635599903668149585571417194179878191193732202792920994644055543125897409) (182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955) := rfl
  have hInt19 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (99808403748395230889001 : Int) * (61925057089316139723673603758635599903668149585571417194179878191193732202792920994644055543125897409 : Int) * (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 : Int) = (2060213700037629888706014764358065781896861181075168198442282879728118377361318887499209536458756573941389586419808330832803 : Int) * 3546060243366639073952809 * 182627604315728244424440137475073976281671929899890898761660645535349366624884795553526737849146121955 := rfl
  have hBridge23 : ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH1) = N3.frac (2060213700037629888706014764358065781896861181075168198442282879728118377361318887499209536458756573941389586419808330832803) (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 + (2060213700037629888706014764358065781896861181075168198442282879728118377361318887499209536458756573941389586419808330832803 : Int) * 1) * (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 : Int) = (217929709368470150845450087074349097170570816649378511422390042736299816537893407717472522323915362165454769794230880007106668 : Int) * 1 * 215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH1)) = N3.frac (217929709368470150845450087074349097170570816649378511422390042736299816537893407717472522323915362165454769794230880007106668) (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217929709368470150845450087074349097170570816649378511422390042736299816537893407717472522323915362165454769794230880007106668 : Int) * 215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 = (217929709368470150845450087074349097170570816649378511422390042736299816537893407717472522323915362165454769794230880007106668 : Int) * 215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G008082P03LogY ^ 2) * q11EdgeS004G008082P03LogH1)) = q11EdgeS004G008082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 0 5 q11EdgeS004G008082P03LogH1 q11EdgeS004G008082P03LogH0 q11EdgeS004G008082P03LogH1_exact hBridge32
theorem q11EdgeS004G008082P03LogP0_exact : (q11EdgeS004G008082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P03LogP0 := by
  have hBridge1 : q11EdgeS004G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G008082P03LogP1_exact : (q11EdgeS004G008082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P03LogP1 := by
  have hBridge1 : q11EdgeS004G008082P03LogP1 = N3.frac (99808403748395230889001) (3546060243366639073952809) := rfl
  have hBridge2 : q11EdgeS004G008082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt4 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge8 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge10 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (99808403748395230889001 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1 * 3546060243366639073952809 := rfl
  have hBridge15 : (q11EdgeS004G008082P03LogP0 * (q11EdgeS004G008082P03LogY ^ 2)) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99808403748395230889001 : Int) * 3546060243366639073952809 = (99808403748395230889001 : Int) * 3546060243366639073952809 := rfl
  have hBridge19 : (q11EdgeS004G008082P03LogP0 * (q11EdgeS004G008082P03LogY ^ 2)) = q11EdgeS004G008082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 0 q11EdgeS004G008082P03LogP0 q11EdgeS004G008082P03LogP1 q11EdgeS004G008082P03LogP0_exact hBridge19
theorem q11EdgeS004G008082P03LogP2_exact : (q11EdgeS004G008082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P03LogP2 := by
  have hBridge1 : q11EdgeS004G008082P03LogP2 = N3.frac (9961717458802675175790341768207116520782778001) (12574543249585467536483209916694147346919958990481) := rfl
  have hBridge2 : q11EdgeS004G008082P03LogP1 = N3.frac (99808403748395230889001) (3546060243366639073952809) := rfl
  have hBridge3 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt4 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge8 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge10 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge9.trans hBridge8
  have hInt11 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12574543249585467536483209916694147346919958990481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99808403748395230889001 : Int) * (99808403748395230889001 : Int) * (12574543249585467536483209916694147346919958990481 : Int) = (9961717458802675175790341768207116520782778001 : Int) * 3546060243366639073952809 * 3546060243366639073952809 := rfl
  have hBridge15 : (q11EdgeS004G008082P03LogP1 * (q11EdgeS004G008082P03LogY ^ 2)) = N3.frac (9961717458802675175790341768207116520782778001) (12574543249585467536483209916694147346919958990481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12574543249585467536483209916694147346919958990481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12574543249585467536483209916694147346919958990481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9961717458802675175790341768207116520782778001 : Int) * 12574543249585467536483209916694147346919958990481 = (9961717458802675175790341768207116520782778001 : Int) * 12574543249585467536483209916694147346919958990481 := rfl
  have hBridge19 : (q11EdgeS004G008082P03LogP1 * (q11EdgeS004G008082P03LogY ^ 2)) = q11EdgeS004G008082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 1 q11EdgeS004G008082P03LogP1 q11EdgeS004G008082P03LogP2 q11EdgeS004G008082P03LogP1_exact hBridge19
theorem q11EdgeS004G008082P03LogP3_exact : (q11EdgeS004G008082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P03LogP3 := by
  have hBridge1 : q11EdgeS004G008082P03LogP3 = N3.frac (994263118155615139054998670102888766523006660669264119189745655667001) (44590087895849371554097824153554535399586975244650666555822428869874211129) := rfl
  have hBridge2 : q11EdgeS004G008082P03LogP2 = N3.frac (9961717458802675175790341768207116520782778001) (12574543249585467536483209916694147346919958990481) := rfl
  have hBridge3 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt4 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge8 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge10 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge9.trans hBridge8
  have hInt11 : (12574543249585467536483209916694147346919958990481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44590087895849371554097824153554535399586975244650666555822428869874211129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9961717458802675175790341768207116520782778001 : Int) * (99808403748395230889001 : Int) * (44590087895849371554097824153554535399586975244650666555822428869874211129 : Int) = (994263118155615139054998670102888766523006660669264119189745655667001 : Int) * 12574543249585467536483209916694147346919958990481 * 3546060243366639073952809 := rfl
  have hBridge15 : (q11EdgeS004G008082P03LogP2 * (q11EdgeS004G008082P03LogY ^ 2)) = N3.frac (994263118155615139054998670102888766523006660669264119189745655667001) (44590087895849371554097824153554535399586975244650666555822428869874211129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44590087895849371554097824153554535399586975244650666555822428869874211129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44590087895849371554097824153554535399586975244650666555822428869874211129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (994263118155615139054998670102888766523006660669264119189745655667001 : Int) * 44590087895849371554097824153554535399586975244650666555822428869874211129 = (994263118155615139054998670102888766523006660669264119189745655667001 : Int) * 44590087895849371554097824153554535399586975244650666555822428869874211129 := rfl
  have hBridge19 : (q11EdgeS004G008082P03LogP2 * (q11EdgeS004G008082P03LogY ^ 2)) = q11EdgeS004G008082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 2 q11EdgeS004G008082P03LogP2 q11EdgeS004G008082P03LogP3 q11EdgeS004G008082P03LogP2_exact hBridge19
theorem q11EdgeS004G008082P03LogP4_exact : (q11EdgeS004G008082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P03LogP4 := by
  have hBridge1 : q11EdgeS004G008082P03LogP4 = N3.frac (99235814729014028388192020518100900069679592366302249352355486621704854447612094438849556001) (158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361) := rfl
  have hBridge2 : q11EdgeS004G008082P03LogP3 = N3.frac (994263118155615139054998670102888766523006660669264119189745655667001) (44590087895849371554097824153554535399586975244650666555822428869874211129) := rfl
  have hBridge3 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt4 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge8 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge10 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge9.trans hBridge8
  have hInt11 : (44590087895849371554097824153554535399586975244650666555822428869874211129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (994263118155615139054998670102888766523006660669264119189745655667001 : Int) * (99808403748395230889001 : Int) * (158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361 : Int) = (99235814729014028388192020518100900069679592366302249352355486621704854447612094438849556001 : Int) * 44590087895849371554097824153554535399586975244650666555822428869874211129 * 3546060243366639073952809 := rfl
  have hBridge15 : (q11EdgeS004G008082P03LogP3 * (q11EdgeS004G008082P03LogY ^ 2)) = N3.frac (99235814729014028388192020518100900069679592366302249352355486621704854447612094438849556001) (158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99235814729014028388192020518100900069679592366302249352355486621704854447612094438849556001 : Int) * 158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361 = (99235814729014028388192020518100900069679592366302249352355486621704854447612094438849556001 : Int) * 158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361 := rfl
  have hBridge19 : (q11EdgeS004G008082P03LogP3 * (q11EdgeS004G008082P03LogY ^ 2)) = q11EdgeS004G008082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 3 q11EdgeS004G008082P03LogP3 q11EdgeS004G008082P03LogP4 q11EdgeS004G008082P03LogP3_exact hBridge19
theorem q11EdgeS004G008082P03LogP5_exact : (q11EdgeS004G008082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P03LogP5 := by
  have hBridge1 : q11EdgeS004G008082P03LogP5 = N3.frac (9904568262774378414600689603970580159757245539238711341296628854808728088269717808046169018845010369997969364445001) (560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049) := rfl
  have hBridge2 : q11EdgeS004G008082P03LogP4 = N3.frac (99235814729014028388192020518100900069679592366302249352355486621704854447612094438849556001) (158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361) := rfl
  have hBridge3 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt4 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge8 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge10 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge9.trans hBridge8
  have hInt11 : (158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99235814729014028388192020518100900069679592366302249352355486621704854447612094438849556001 : Int) * (99808403748395230889001 : Int) * (560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049 : Int) = (9904568262774378414600689603970580159757245539238711341296628854808728088269717808046169018845010369997969364445001 : Int) * 158119137935695449718129989155908204572876129783455323603169390073895555519380775371018820648611361 * 3546060243366639073952809 := rfl
  have hBridge15 : (q11EdgeS004G008082P03LogP4 * (q11EdgeS004G008082P03LogY ^ 2)) = N3.frac (9904568262774378414600689603970580159757245539238711341296628854808728088269717808046169018845010369997969364445001) (560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9904568262774378414600689603970580159757245539238711341296628854808728088269717808046169018845010369997969364445001 : Int) * 560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049 = (9904568262774378414600689603970580159757245539238711341296628854808728088269717808046169018845010369997969364445001 : Int) * 560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049 := rfl
  have hBridge19 : (q11EdgeS004G008082P03LogP4 * (q11EdgeS004G008082P03LogY ^ 2)) = q11EdgeS004G008082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 4 q11EdgeS004G008082P03LogP4 q11EdgeS004G008082P03LogP5 q11EdgeS004G008082P03LogP4_exact hBridge19
theorem q11EdgeS004G008082P03LogP6_exact : (q11EdgeS004G008082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P03LogP6 := by
  have hBridge1 : q11EdgeS004G008082P03LogP6 = N3.frac (988559148124526710753869173947809704009454455464699866862184916084230692094702579863638520226673304096174609637428977118738108706200334001) (1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641) := rfl
  have hBridge2 : q11EdgeS004G008082P03LogP5 = N3.frac (9904568262774378414600689603970580159757245539238711341296628854808728088269717808046169018845010369997969364445001) (560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049) := rfl
  have hBridge3 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hInt4 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge8 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge10 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge9.trans hBridge8
  have hInt11 : (560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9904568262774378414600689603970580159757245539238711341296628854808728088269717808046169018845010369997969364445001 : Int) * (99808403748395230889001 : Int) * (1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641 : Int) = (988559148124526710753869173947809704009454455464699866862184916084230692094702579863638520226673304096174609637428977118738108706200334001 : Int) * 560699988749175379108426161844132549061490793424164527854409765861225190027356074883047565681705469068865922617691095263049 * 3546060243366639073952809 := rfl
  have hBridge15 : (q11EdgeS004G008082P03LogP5 * (q11EdgeS004G008082P03LogY ^ 2)) = N3.frac (988559148124526710753869173947809704009454455464699866862184916084230692094702579863638520226673304096174609637428977118738108706200334001) (1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (988559148124526710753869173947809704009454455464699866862184916084230692094702579863638520226673304096174609637428977118738108706200334001 : Int) * 1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641 = (988559148124526710753869173947809704009454455464699866862184916084230692094702579863638520226673304096174609637428977118738108706200334001 : Int) * 1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641 := rfl
  have hBridge19 : (q11EdgeS004G008082P03LogP5 * (q11EdgeS004G008082P03LogY ^ 2)) = q11EdgeS004G008082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03LogY ^ 2) 5 q11EdgeS004G008082P03LogP5 q11EdgeS004G008082P03LogP6 q11EdgeS004G008082P03LogP5_exact hBridge19
def q11EdgeS004G008082P03LogPositive : QI := ⟨((287949726925 : Rat) / 274877906944), ((71987431755 : Rat) / 68719476736)⟩
theorem q11EdgeS004G008082P03LogPositive_exact : logPos q11EdgeS004G008082P03LogArgument q11EdgeS004G008082P03LogK = q11EdgeS004G008082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G008082P03LogArgument q11EdgeS004G008082P03LogK q11EdgeS004G008082P03LogDown q11EdgeS004G008082P03LogUp q11EdgeS004G008082P03LogY q11EdgeS004G008082P03LogH0 q11EdgeS004G008082P03LogP6 q11EdgeS004G008082P03LogPositive
    q11EdgeS004G008082P03LogDown_exact q11EdgeS004G008082P03LogUp_exact q11EdgeS004G008082P03LogY_exact q11EdgeS004G008082P03LogH0_exact q11EdgeS004G008082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P03LogDown = N3.frac (783586947277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P03LogUp = N3.frac (391793473639) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G008082P03LogY = N3.frac (-315924680499) (1883098575053) := rfl
  have hBridge7 : q11EdgeS004G008082P03LogH0 = N3.frac (217929709368470150845450087074349097170570816649378511422390042736299816537893407717472522323915362165454769794230880007106668) (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865) := rfl
  have hBridge8 : q11EdgeS004G008082P03LogP6 = N3.frac (988559148124526710753869173947809704009454455464699866862184916084230692094702579863638520226673304096174609637428977118738108706200334001) (1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (783586947277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783586947276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G008082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1883098575053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1883098575052 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-315924680499 : Int) * 1 < (0 : Int) * 1883098575053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315924680498 rfl
  have hBridge16 : q11EdgeS004G008082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G008082P03LogY) = N3.frac (315924680499) (1883098575053) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-315924680499) (1883098575053))
  have hInt18 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-315924680499 : Int) * (217929709368470150845450087074349097170570816649378511422390042736299816537893407717472522323915362165454769794230880007106668 : Int) * (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 : Int) = (-68849373803473859470267153486815468182001690155408415928034796286424475249206291159660847474994605778839170922277986739684780937312467332 : Int) * 1883098575053 * 215869495668432520956744072309991031388673955468303343223947759856571698160532088829973312787456605591513380207811071676273865 := rfl
  have hBridge22 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0) = N3.frac (-68849373803473859470267153486815468182001690155408415928034796286424475249206291159660847474994605778839170922277986739684780937312467332) (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-68849373803473859470267153486815468182001690155408415928034796286424475249206291159660847474994605778839170922277986739684780937312467332 : Int) * (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 : Int) = (-137698747606947718940534306973630936364003380310816831856069592572848950498412582319321694949989211557678341844555973479369561874624934664 : Int) * 1 * 406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) = N3.frac (-137698747606947718940534306973630936364003380310816831856069592572848950498412582319321694949989211557678341844555973479369561874624934664) (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3744119586713697407321437273105289610777339788374422075072503904694416780371057385621344937442957867147362751207321626325855948842280279541134038637247811670973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (315924680499 : Int) * (988559148124526710753869173947809704009454455464699866862184916084230692094702579863638520226673304096174609637428977118738108706200334001 : Int) * (3744119586713697407321437273105289610777339788374422075072503904694416780371057385621344937442957867147362751207321626325855948842280279541134038637247811670973 : Int) = (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499 : Int) * 1883098575053 * 1988275938559572635531190884907411973309600615989533762153188722635137556764066424463652635362641213550460451540168162675300753291945611300067454641 := rfl
  have hBridge32 : ((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) = N3.frac (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499) (3744119586713697407321437273105289610777339788374422075072503904694416780371057385621344937442957867147362751207321626325855948842280279541134038637247811670973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1883098575053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-315924680499 : Int) * (-315924680499 : Int) * (3546060243366639073952809 : Int) = (99808403748395230889001 : Int) * 1883098575053 * 1883098575053 := rfl
  have hBridge37 : (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) = N3.frac (99808403748395230889001) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G008082P03LogY ^ 2) = (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogY) := pow_two q11EdgeS004G008082P03LogY
  have hBridge39 : (q11EdgeS004G008082P03LogY ^ 2) = N3.frac (99808403748395230889001) (3546060243366639073952809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3546060243366639073952809 - (99808403748395230889001 : Int) * 1) * (3546060243366639073952809 : Int) = (3446251839618243843063808 : Int) * 1 * 3546060243366639073952809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2)) = N3.frac (3446251839618243843063808) (3546060243366639073952809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3744119586713697407321437273105289610777339788374422075072503904694416780371057385621344937442957867147362751207321626325855948842280279541134038637247811670973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3546060243366639073952809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3638736549273191673711682433821361528318293790730475709951496097045726859388859383964940796429223691277325163199285217383471748758362802736779918161605742821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3446251839618243843063808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499 : Int) * 3546060243366639073952809 * (3638736549273191673711682433821361528318293790730475709951496097045726859388859383964940796429223691277325163199285217383471748758362802736779918161605742821376 : Int) = (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499 : Int) * 3744119586713697407321437273105289610777339788374422075072503904694416780371057385621344937442957867147362751207321626325855948842280279541134038637247811670973 * (3446251839618243843063808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))) = N3.frac (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499) (3638736549273191673711682433821361528318293790730475709951496097045726859388859383964940796429223691277325163199285217383471748758362802736779918161605742821376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3638736549273191673711682433821361528318293790730475709951496097045726859388859383964940796429223691277325163199285217383471748758362802736779918161605742821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499 : Int) * (1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688 : Int) = (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499 : Int) * 1 * 3638736549273191673711682433821361528318293790730475709951496097045726859388859383964940796429223691277325163199285217383471748758362802736779918161605742821376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2)))) = N3.frac (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499) (1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G008082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G008082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G008082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((391793473639 : Int) * 1099511627776 - (783586947277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G008082P03LogUp - q11EdgeS004G008082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (783586947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (783586947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (783586947277 : Int) = (1 : Int) * 1099511627776 * (783586947277 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G008082P03LogUp - q11EdgeS004G008082P03LogDown) / q11EdgeS004G008082P03LogDown) = N3.frac (1) (783586947277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-137698747606947718940534306973630936364003380310816831856069592572848950498412582319321694949989211557678341844555973479369561874624934664 : Int) * 1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688 - (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499 : Int) * 406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845) * (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) = (-237272281247025353955489905719620428599197894376971002311420210555782651461966972203430485963658317365040422284680933920676463633775769266654252195323580159922371 : Int) * 406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 * 1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) = N3.frac (-237272281247025353955489905719620428599197894376971002311420210555782651461966972203430485963658317365040422284680933920676463633775769266654252195323580159922371) (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G008082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-237272281247025353955489905719620428599197894376971002311420210555782651461966972203430485963658317365040422284680933920676463633775769266654252195323580159922371 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880) * (66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 : Int) = (69977475264138461561914065888393652530909132082453380845748257284454891611562349075624362730411399395258471490097435942574067581568330009695487639316969634733412569374409836717 : Int) * 700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) + ((q11EdgeS004G008082P03LogK : Rat) * L2.lo)) = N3.frac (69977475264138461561914065888393652530909132082453380845748257284454891611562349075624362730411399395258471490097435942574067581568330009695487639316969634733412569374409836717) (66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-137698747606947718940534306973630936364003380310816831856069592572848950498412582319321694949989211557678341844555973479369561874624934664 : Int) * 1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688 + (312310233025604716160507506207506835240038658117977330011363607278967707572228557593851030490240912654236631517820795828041718579061870779553011346499 : Int) * 406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845) * (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) = (-237272281006546474525774274276029648819417631242141235560577666447032673857161837372814496616393023887554919540918727651954450846183645960776611695067761423118141 : Int) * 406503539690635035967729322817348505303221721345575202932572009651221600463826397720004363306077397441451078459112442093828163290084889845 * 1819368274636595836855841216910680764159146895365237854975748048522863429694429691982470398214611845638662581599642608691735874379181401368389959080802871410688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) = N3.frac (-237272281006546474525774274276029648819417631242141235560577666447032673857161837372814496616393023887554919540918727651954450846183645960776611695067761423118141) (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (783586947277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-237272281006546474525774274276029648819417631242141235560577666447032673857161837372814496616393023887554919540918727651954450846183645960776611695067761423118141 : Int) * 783586947277 + (1 : Int) * 700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880) * (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) = (-237272281005652563788530362372309620069142693175344783793990238294249846298957936884908749258067823142401944252570144506090352024050046869691984565238366218448701 : Int) * 700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 * 783586947277 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) + ((q11EdgeS004G008082P03LogUp - q11EdgeS004G008082P03LogDown) / q11EdgeS004G008082P03LogDown)) = N3.frac (-237272281005652563788530362372309620069142693175344783793990238294249846298957936884908749258067823142401944252570144506090352024050046869691984565238366218448701) (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G008082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-237272281005652563788530362372309620069142693175344783793990238294249846298957936884908749258067823142401944252570144506090352024050046869691984565238366218448701 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880) * (66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 : Int) = (69977475287157564628202103848329888657278055168490772766394210975075699098224294544134450844811805764035267853807461781018575351873720101177164146633290399325328679269373884243 : Int) * 700456785735089397189498868510612094201271554715616574165662998681302420432355431413251103312625560570885093915862404346318311635984839526830134246109105493114880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) + ((q11EdgeS004G008082P03LogUp - q11EdgeS004G008082P03LogDown) / q11EdgeS004G008082P03LogDown)) + ((q11EdgeS004G008082P03LogK : Rat) * L2.hi)) = N3.frac (69977475287157564628202103848329888657278055168490772766394210975075699098224294544134450844811805764035267853807461781018575351873720101177164146633290399325328679269373884243) (66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1151798907700 : Int) * 66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 ≤ (69977475264138461561914065888393652530909132082453380845748257284454891611562349075624362730411399395258471490097435942574067581568330009695487639316969634733412569374409836717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43907829183345738268661575586506382523500217422124431846880932393603615695704822593974815310272616000047505040624798546438659061963317944721651615790864368235885568055041851392 rfl
  have hInt115 : (69977475264138461561914065888393652530909132082453380845748257284454891611562349075624362730411399395258471490097435942574067581568330009695487639316969634733412569374409836717 : Int) * 1099511627776 < ((1151798907700 : Int)+1) * 66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22892935447457312458181196755280201777615920532169446152011184027266442405220187268281340019682061636183449503047992395402305411378131747702181682521237519764114431944958148607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) + ((q11EdgeS004G008082P03LogK : Rat) * L2.lo))) = N3.frac (1151798907700) 1099511627776 := root129_rdn_cert (1151798907700 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1151798908080 : Int)-1) * 66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 < (69977475287157564628202103848329888657278055168490772766394210975075699098224294544134450844811805764035267853807461781018575351873720101177164146633290399325328679269373884243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36189516466862960202020114519982391029602021015848234029167552519054666161600016940473258027102503749803977067776969964272899777233572752915048763310835177685505848364727533567 rfl
  have hInt119 : (69977475287157564628202103848329888657278055168490772766394210975075699098224294544134450844811805764035267853807461781018575351873720101177164146633290399325328679269373884243 : Int) * 1099511627776 ≤ (1151798908080 : Int) * 66800764630803050726842772341786584301116137954293877998892116420870058100925009862256155329954677636230954543672790941840964473341449692423833298312101888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30611248163940090524822657821804193271514116938445643969724563901815391939324992921782897302852173886426977475895820977568064696107876939508784535001266710314494151635272466432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) + ((q11EdgeS004G008082P03LogUp - q11EdgeS004G008082P03LogDown) / q11EdgeS004G008082P03LogDown)) + ((q11EdgeS004G008082P03LogK : Rat) * L2.hi))) = N3.frac (1151798908080) 1099511627776 := root129_rup_cert (1151798908080 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G008082P03LogPositive.lo = N3.frac (287949726925) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G008082P03LogPositive.hi = N3.frac (71987431755) (68719476736) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1151798907700 : Int) * 274877906944 = (287949726925 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) + ((q11EdgeS004G008082P03LogK : Rat) * L2.lo))) = q11EdgeS004G008082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1151798908080 : Int) * 68719476736 = (71987431755 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G008082P03LogY * q11EdgeS004G008082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G008082P03LogY) * q11EdgeS004G008082P03LogP6) / ((1 : Rat) - (q11EdgeS004G008082P03LogY ^ 2))))) + ((q11EdgeS004G008082P03LogUp - q11EdgeS004G008082P03LogDown) / q11EdgeS004G008082P03LogDown)) + ((q11EdgeS004G008082P03LogK : Rat) * L2.hi))) = q11EdgeS004G008082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G008082P03LogValue : QI := ⟨((287949726925 : Rat) / 274877906944), ((71987431755 : Rat) / 68719476736)⟩
theorem q11EdgeS004G008082P03LogValue_exact : logI q11EdgeS004G008082P03LogArgument = q11EdgeS004G008082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G008082P03LogArgument q11EdgeS004G008082P03LogK q11EdgeS004G008082P03LogPositive q11EdgeS004G008082P03LogValue q11EdgeS004G008082P03LogK_exact q11EdgeS004G008082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P03LogArgument = N3.frac (1301648256715020803619890355959589678001) (456610909135523597415117259944751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (456610909135523597415117259944751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456610909135523597415117259944751562499 rfl
  have hInt7 : (0 : Int) * 456610909135523597415117259944751562500 < (1301648256715020803619890355959589678001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1301648256715020803619890355959589678000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G008082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P03LogPositive.lo = N3.frac (287949726925) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G008082P03LogPositive.hi = N3.frac (71987431755) (68719476736) := rfl
  have hBridge11 : q11EdgeS004G008082P03LogValue.lo = N3.frac (287949726925) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G008082P03LogValue.hi = N3.frac (71987431755) (68719476736) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (287949726925 : Int) * 274877906944 = (287949726925 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G008082P03LogPositive.lo = q11EdgeS004G008082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (71987431755 : Int) * 68719476736 = (71987431755 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS004G008082P03LogPositive.hi = q11EdgeS004G008082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G008082P03AtanMagnitude : Rat := ((33368766707564807751 : Rat) / 13717640654687500000)
def q11EdgeS004G008082P03AtanReduced : Rat := ((13717640654687500000 : Rat) / 33368766707564807751)
def q11EdgeS004G008082P03AtanRatio : Rat := ((-5933485398189807751 : Rat) / 80455174069817115502)
def q11EdgeS004G008082P03AtanDown : Rat := ((-81087838837 : Rat) / 1099511627776)
def q11EdgeS004G008082P03AtanUp : Rat := ((-20271959709 : Rat) / 274877906944)
def q11EdgeS004G008082P03AtanIndex : Nat := 2
theorem q11EdgeS004G008082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G008082P03AtanArgument = q11EdgeS004G008082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G008082P03AtanArgument = N3.frac (33368766707564807751) (13717640654687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13717640654687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13717640654687499999 rfl
  have hInt5 : (0 : Int) * 13717640654687500000 ≤ (33368766707564807751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33368766707564807751 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G008082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G008082P03AtanMagnitude = N3.frac (33368766707564807751) (13717640654687500000) := rfl
  have hInt8 : (13717640654687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13717640654687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33368766707564807751 : Int) * 13717640654687500000 = (33368766707564807751 : Int) * 13717640654687500000 := rfl
  have hBridge11 : q11EdgeS004G008082P03AtanArgument = q11EdgeS004G008082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G008082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G008082P03AtanMagnitude = q11EdgeS004G008082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G008082P03AtanMagnitude = N3.frac (33368766707564807751) (13717640654687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (13717640654687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13717640654687499999 rfl
  have hInt5 : (1 : Int) * 13717640654687500000 < (33368766707564807751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19651126052877307750 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (13717640654687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 13717640654687500000 * (33368766707564807751 : Int) = (13717640654687500000 : Int) * 1 * (33368766707564807751 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G008082P03AtanMagnitude) = N3.frac (13717640654687500000) (33368766707564807751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G008082P03AtanReduced = N3.frac (13717640654687500000) (33368766707564807751) := rfl
  have hInt14 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (13717640654687500000 : Int) * 33368766707564807751 = (13717640654687500000 : Int) * 33368766707564807751 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G008082P03AtanMagnitude) = q11EdgeS004G008082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G008082P03AtanIndex_exact : atIdx q11EdgeS004G008082P03AtanReduced = q11EdgeS004G008082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G008082P03AtanReduced = N3.frac (13717640654687500000) (33368766707564807751) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (33368766707564807751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33368766707564807750 rfl
  have hInt12 : (1 : Int) * 33368766707564807751 ≤ (13717640654687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76372358529935192249 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (33368766707564807751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33368766707564807750 rfl
  have hInt24 : (3 : Int) * 33368766707564807751 ≤ (13717640654687500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9634825114805576747 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G008082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (33368766707564807751 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33368766707564807750 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (13717640654687500000 : Int) * 8 < (5 : Int) * 33368766707564807751 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57102708300324038754 rfl
  have hBridge37 : q11EdgeS004G008082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G008082P03AtanIndex]
theorem q11EdgeS004G008082P03AtanRatio_exact : (q11EdgeS004G008082P03AtanReduced - (q11EdgeS004G008082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G008082P03AtanReduced * ((q11EdgeS004G008082P03AtanIndex : Rat) / 4)) = q11EdgeS004G008082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G008082P03AtanReduced = N3.frac (13717640654687500000) (33368766707564807751) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G008082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G008082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G008082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G008082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66737533415129615502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((13717640654687500000 : Int) * 2 - (1 : Int) * 33368766707564807751) * (66737533415129615502 : Int) = (-5933485398189807751 : Int) * 33368766707564807751 * 2 := rfl
  have hBridge16 : (q11EdgeS004G008082P03AtanReduced - ((q11EdgeS004G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5933485398189807751) (66737533415129615502) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13717640654687500000 : Int) * (1 : Int) * (33368766707564807751 : Int) = (6858820327343750000 : Int) * 33368766707564807751 * 2 := rfl
  have hBridge22 : (q11EdgeS004G008082P03AtanReduced * ((q11EdgeS004G008082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (6858820327343750000) (33368766707564807751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 33368766707564807751 + (6858820327343750000 : Int) * 1) * (33368766707564807751 : Int) = (40227587034908557751 : Int) * 1 * 33368766707564807751 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G008082P03AtanReduced * ((q11EdgeS004G008082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (40227587034908557751) (33368766707564807751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (66737533415129615502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33368766707564807751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80455174069817115502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40227587034908557751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5933485398189807751 : Int) * 33368766707564807751 * (80455174069817115502 : Int) = (-5933485398189807751 : Int) * 66737533415129615502 * (40227587034908557751 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G008082P03AtanReduced - ((q11EdgeS004G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P03AtanReduced * ((q11EdgeS004G008082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5933485398189807751) (80455174069817115502) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G008082P03AtanRatio = N3.frac (-5933485398189807751) (80455174069817115502) := rfl
  have hInt35 : (80455174069817115502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (80455174069817115502 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5933485398189807751 : Int) * 80455174069817115502 = (-5933485398189807751 : Int) * 80455174069817115502 := rfl
  have hBridge38 : ((q11EdgeS004G008082P03AtanReduced - ((q11EdgeS004G008082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G008082P03AtanReduced * ((q11EdgeS004G008082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G008082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G008082P03AtanDown_exact : rdn q11EdgeS004G008082P03AtanRatio = q11EdgeS004G008082P03AtanDown := by
  have hBridge1 : q11EdgeS004G008082P03AtanRatio = N3.frac (-5933485398189807751) (80455174069817115502) := rfl
  have hInt2 : 0 < (80455174069817115502 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-81087838837 : Int) * 80455174069817115502 ≤ (-5933485398189807751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27308603775878659398 rfl
  have hInt4 : (-5933485398189807751 : Int) * 1099511627776 < ((-81087838837 : Int)+1) * 80455174069817115502 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53146570293938456103 rfl
  have hBridge5 : (rdn q11EdgeS004G008082P03AtanRatio) = N3.frac (-81087838837) 1099511627776 := root129_rdn_cert (-81087838837 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-81087838837 : Int) * 1099511627776 = (-81087838837 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G008082P03AtanRatio) = q11EdgeS004G008082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G008082P03AtanUp_exact : rup q11EdgeS004G008082P03AtanRatio = q11EdgeS004G008082P03AtanUp := by
  have hBridge1 : q11EdgeS004G008082P03AtanRatio = N3.frac (-5933485398189807751) (80455174069817115502) := rfl
  have hInt2 : 0 < (80455174069817115502 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-81087838836 : Int)-1) * 80455174069817115502 < (-5933485398189807751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27308603775878659397 rfl
  have hInt4 : (-5933485398189807751 : Int) * 1099511627776 ≤ (-81087838836 : Int) * 80455174069817115502 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53146570293938456104 rfl
  have hBridge5 : (rup q11EdgeS004G008082P03AtanRatio) = N3.frac (-81087838836) 1099511627776 := root129_rup_cert (-81087838836 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G008082P03AtanUp = N3.frac (-20271959709) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-81087838836 : Int) * 274877906944 = (-20271959709 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G008082P03AtanRatio) = q11EdgeS004G008082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G008082P03AtanH0 : Rat := ((8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G008082P03AtanH1 : Rat := ((2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G008082P03AtanH2 : Rat := ((1219688237246429121809665139852269368935121409576212465140947244116135632013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G008082P03AtanH3 : Rat := ((144079314784443250095717603725321158555371907166479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G008082P03AtanH4 : Rat := ((13239006877295623352154815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G008082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G008082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G008082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G008082P03AtanP1 : Rat := ((6575237607255285512569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G008082P03AtanP2 : Rat := ((43233749591864212254597090657693617056979761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G008082P03AtanP3 : Rat := ((284272176219083419578695899102917664172035462718822606565944116009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G008082P03AtanP4 : Rat := ((1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G008082P03AtanP5 : Rat := ((12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G008082P03AtanP6 : Rat := ((80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G008082P03AtanH6_exact : hsum (-q11EdgeS004G008082P03AtanDown ^ 2) 6 0 = q11EdgeS004G008082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge8 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (-6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G008082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G008082P03AtanH5_exact : hsum (-q11EdgeS004G008082P03AtanDown ^ 2) 5 1 = q11EdgeS004G008082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge8 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (-6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6575237607255285512569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH6)) = q11EdgeS004G008082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P03AtanDown ^ 2) 5 0 q11EdgeS004G008082P03AtanH6 q11EdgeS004G008082P03AtanH5 q11EdgeS004G008082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d4a30fd26db112c : q11EdgeS004G008082P03AtanH4 = N3.frac (13239006877295623352154815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanH4_exact : hsum (-q11EdgeS004G008082P03AtanDown ^ 2) 4 2 = q11EdgeS004G008082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge8 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (-6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P03AtanH4 = N3.frac (13239006877295623352154815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d4a30fd26db112c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6575237607255285512569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6575237607255285512569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH5) = N3.frac (-6575237607255285512569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6575237607255285512569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239006877295623352154815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH5)) = N3.frac (13239006877295623352154815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239006877295623352154815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239006877295623352154815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH5)) = q11EdgeS004G008082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P03AtanDown ^ 2) 4 1 q11EdgeS004G008082P03AtanH5 q11EdgeS004G008082P03AtanH4 q11EdgeS004G008082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8ae5786d27b5c0dd : q11EdgeS004G008082P03AtanH3 = N3.frac (144079314784443250095717603725321158555371907166479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanH3_exact : hsum (-q11EdgeS004G008082P03AtanDown ^ 2) 3 3 = q11EdgeS004G008082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge8 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (-6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P03AtanH3 = N3.frac (144079314784443250095717603725321158555371907166479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ae5786d27b5c0dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P03AtanH4 = N3.frac (13239006877295623352154815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0d4a30fd26db112c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6575237607255285512569 : Int) * (13239006877295623352154815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-87049615902305543778170673370122912937916369735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH4) = N3.frac (-87049615902305543778170673370122912937916369735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-87049615902305543778170673370122912937916369735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144079314784443250095717603725321158555371907166479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH4)) = N3.frac (144079314784443250095717603725321158555371907166479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144079314784443250095717603725321158555371907166479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144079314784443250095717603725321158555371907166479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH4)) = q11EdgeS004G008082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P03AtanDown ^ 2) 3 2 q11EdgeS004G008082P03AtanH4 q11EdgeS004G008082P03AtanH3 q11EdgeS004G008082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82bcbb9d1d109339 : q11EdgeS004G008082P03AtanH2 = N3.frac (1219688237246429121809665139852269368935121409576212465140947244116135632013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanH2_exact : hsum (-q11EdgeS004G008082P03AtanDown ^ 2) 2 4 = q11EdgeS004G008082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge8 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (-6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P03AtanH2 = N3.frac (1219688237246429121809665139852269368935121409576212465140947244116135632013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82bcbb9d1d109339
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P03AtanH3 = N3.frac (144079314784443250095717603725321158555371907166479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ae5786d27b5c0dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6575237607255285512569 : Int) * (144079314784443250095717603725321158555371907166479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-947355728998243718312005632514632506664986191718294567465170675929974551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH3) = N3.frac (-947355728998243718312005632514632506664986191718294567465170675929974551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-947355728998243718312005632514632506664986191718294567465170675929974551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219688237246429121809665139852269368935121409576212465140947244116135632013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH3)) = N3.frac (1219688237246429121809665139852269368935121409576212465140947244116135632013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219688237246429121809665139852269368935121409576212465140947244116135632013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219688237246429121809665139852269368935121409576212465140947244116135632013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH3)) = q11EdgeS004G008082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P03AtanDown ^ 2) 2 3 q11EdgeS004G008082P03AtanH3 q11EdgeS004G008082P03AtanH2 q11EdgeS004G008082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6d3e10c5a52df85d : q11EdgeS004G008082P03AtanH1 = N3.frac (2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanH1_exact : hsum (-q11EdgeS004G008082P03AtanDown ^ 2) 1 5 = q11EdgeS004G008082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge8 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (-6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P03AtanH1 = N3.frac (2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d3e10c5a52df85d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P03AtanH2 = N3.frac (1219688237246429121809665139852269368935121409576212465140947244116135632013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82bcbb9d1d109339
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6575237607255285512569 : Int) * (1219688237246429121809665139852269368935121409576212465140947244116135632013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8019739966669627625002728859159664881001805490142822768166842059348578245168966367072963470271397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH2) = N3.frac (-8019739966669627625002728859159664881001805490142822768166842059348578245168966367072963470271397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8019739966669627625002728859159664881001805490142822768166842059348578245168966367072963470271397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH2)) = N3.frac (2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH2)) = q11EdgeS004G008082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P03AtanDown ^ 2) 1 4 q11EdgeS004G008082P03AtanH2 q11EdgeS004G008082P03AtanH1 q11EdgeS004G008082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d3f4c30373860bb1 : q11EdgeS004G008082P03AtanH0 = N3.frac (8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanH0_exact : hsum (-q11EdgeS004G008082P03AtanDown ^ 2) 0 6 = q11EdgeS004G008082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge8 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (-6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G008082P03AtanH0 = N3.frac (8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3f4c30373860bb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G008082P03AtanH1 = N3.frac (2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d3e10c5a52df85d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6575237607255285512569 : Int) * (2459045286521981517541247341766673027485121917831791126520666214975315205031470868909448246941473883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16168807045883181742696287214264072101835232112930923289082724658257213317063177361577169559455342105277350627765981735427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH1) = N3.frac (-16168807045883181742696287214264072101835232112930923289082724658257213317063177361577169559455342105277350627765981735427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16168807045883181742696287214264072101835232112930923289082724658257213317063177361577169559455342105277350627765981735427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH1)) = N3.frac (8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G008082P03AtanDown ^ 2)) * q11EdgeS004G008082P03AtanH1)) = q11EdgeS004G008082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G008082P03AtanDown ^ 2) 0 5 q11EdgeS004G008082P03AtanH1 q11EdgeS004G008082P03AtanH0 q11EdgeS004G008082P03AtanH1_exact hBridge33
theorem q11EdgeS004G008082P03AtanP0_exact : (q11EdgeS004G008082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G008082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G008082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb1f8c2d17e2176a : q11EdgeS004G008082P03AtanP1 = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanP1_exact : (q11EdgeS004G008082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G008082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G008082P03AtanP1 = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb1f8c2d17e2176a
  have hBridge2 : q11EdgeS004G008082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge10 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6575237607255285512569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P03AtanP0 * (q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6575237607255285512569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6575237607255285512569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P03AtanP0 * (q11EdgeS004G008082P03AtanDown ^ 2)) = q11EdgeS004G008082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03AtanDown ^ 2) 0 q11EdgeS004G008082P03AtanP0 q11EdgeS004G008082P03AtanP1 q11EdgeS004G008082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d1d3f98f40e89b8a : q11EdgeS004G008082P03AtanP2 = N3.frac (43233749591864212254597090657693617056979761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanP2_exact : (q11EdgeS004G008082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G008082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G008082P03AtanP2 = N3.frac (43233749591864212254597090657693617056979761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1d3f98f40e89b8a
  have hBridge2 : q11EdgeS004G008082P03AtanP1 = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_bb1f8c2d17e2176a
  have hBridge3 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge10 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6575237607255285512569 : Int) * (6575237607255285512569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (43233749591864212254597090657693617056979761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P03AtanP1 * (q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (43233749591864212254597090657693617056979761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43233749591864212254597090657693617056979761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (43233749591864212254597090657693617056979761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P03AtanP1 * (q11EdgeS004G008082P03AtanDown ^ 2)) = q11EdgeS004G008082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03AtanDown ^ 2) 1 q11EdgeS004G008082P03AtanP1 q11EdgeS004G008082P03AtanP2 q11EdgeS004G008082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0c6d9959818ff972 : q11EdgeS004G008082P03AtanP3 = N3.frac (284272176219083419578695899102917664172035462718822606565944116009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanP3_exact : (q11EdgeS004G008082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G008082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G008082P03AtanP3 = N3.frac (284272176219083419578695899102917664172035462718822606565944116009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c6d9959818ff972
  have hBridge2 : q11EdgeS004G008082P03AtanP2 = N3.frac (43233749591864212254597090657693617056979761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d1d3f98f40e89b8a
  have hBridge3 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge10 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43233749591864212254597090657693617056979761 : Int) * (6575237607255285512569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (284272176219083419578695899102917664172035462718822606565944116009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P03AtanP2 * (q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (284272176219083419578695899102917664172035462718822606565944116009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (284272176219083419578695899102917664172035462718822606565944116009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (284272176219083419578695899102917664172035462718822606565944116009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P03AtanP2 * (q11EdgeS004G008082P03AtanDown ^ 2)) = q11EdgeS004G008082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03AtanDown ^ 2) 2 q11EdgeS004G008082P03AtanP2 q11EdgeS004G008082P03AtanP3 q11EdgeS004G008082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_17389d51056242bd : q11EdgeS004G008082P03AtanP4 = N3.frac (1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanP4_exact : (q11EdgeS004G008082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G008082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G008082P03AtanP4 = N3.frac (1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17389d51056242bd
  have hBridge2 : q11EdgeS004G008082P03AtanP3 = N3.frac (284272176219083419578695899102917664172035462718822606565944116009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0c6d9959818ff972
  have hBridge3 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge10 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (284272176219083419578695899102917664172035462718822606565944116009 : Int) * (6575237607255285512569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P03AtanP3 * (q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P03AtanP3 * (q11EdgeS004G008082P03AtanDown ^ 2)) = q11EdgeS004G008082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03AtanDown ^ 2) 3 q11EdgeS004G008082P03AtanP3 q11EdgeS004G008082P03AtanP4 q11EdgeS004G008082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_949a4b9a8635d603 : q11EdgeS004G008082P03AtanP5 = N3.frac (12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanP5_exact : (q11EdgeS004G008082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G008082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G008082P03AtanP5 = N3.frac (12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_949a4b9a8635d603
  have hBridge2 : q11EdgeS004G008082P03AtanP4 = N3.frac (1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_17389d51056242bd
  have hBridge3 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge10 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1869157103772018939699195175004698461523630735388011149550380596484119219017767163617121 : Int) * (6575237607255285512569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P03AtanP4 * (q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P03AtanP4 * (q11EdgeS004G008082P03AtanDown ^ 2)) = q11EdgeS004G008082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03AtanDown ^ 2) 4 q11EdgeS004G008082P03AtanP4 q11EdgeS004G008082P03AtanP5 q11EdgeS004G008082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b6d2dd03a0b9204b : q11EdgeS004G008082P03AtanP6 = N3.frac (80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanP6_exact : (q11EdgeS004G008082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G008082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G008082P03AtanP6 = N3.frac (80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b6d2dd03a0b9204b
  have hBridge2 : q11EdgeS004G008082P03AtanP5 = N3.frac (12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_949a4b9a8635d603
  have hBridge3 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-81087838837 : Int) * (-81087838837 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6575237607255285512569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G008082P03AtanDown ^ 2) = (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanDown) := pow_two q11EdgeS004G008082P03AtanDown
  have hBridge10 : (q11EdgeS004G008082P03AtanDown ^ 2) = N3.frac (6575237607255285512569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12290152082590149215934840760664924668833065434237662444448374472575928491619572589480470811351341022549093849 : Int) * (6575237607255285512569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G008082P03AtanP5 * (q11EdgeS004G008082P03AtanDown ^ 2)) = N3.frac (80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G008082P03AtanP5 * (q11EdgeS004G008082P03AtanDown ^ 2)) = q11EdgeS004G008082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G008082P03AtanDown ^ 2) 5 q11EdgeS004G008082P03AtanP5 q11EdgeS004G008082P03AtanP6 q11EdgeS004G008082P03AtanP5_exact hBridge19
def q11EdgeS004G008082P03AtanSeries : QI := ⟨((-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733 : Rat) / (45045 * 2 ^ 520)), ((-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G008082P03AtanShifted : QI := ⟨((5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G008082P03AtanPositive : QI := ⟨((3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151 : Rat) / (859165191650390625 * 2 ^ 520)), ((17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G008082P03AtanValue : QI := ⟨((1298264195821 : Rat) / 1099511627776), ((1298264195823 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9eb1d792fc3f807a : q11EdgeS004G008082P03AtanSeries.lo = N3.frac (-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39211be31edf7b20 : q11EdgeS004G008082P03AtanSeries.hi = N3.frac (-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanSeries_exact : atser q11EdgeS004G008082P03AtanRatio = q11EdgeS004G008082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G008082P03AtanRatio q11EdgeS004G008082P03AtanDown q11EdgeS004G008082P03AtanUp q11EdgeS004G008082P03AtanH0 q11EdgeS004G008082P03AtanP6 q11EdgeS004G008082P03AtanSeries
    q11EdgeS004G008082P03AtanDown_exact q11EdgeS004G008082P03AtanUp_exact q11EdgeS004G008082P03AtanH0_exact q11EdgeS004G008082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P03AtanDown = N3.frac (-81087838837) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G008082P03AtanUp = N3.frac (-20271959709) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G008082P03AtanH0 = N3.frac (8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d3f4c30373860bb1
  have hBridge7 : q11EdgeS004G008082P03AtanP6 = N3.frac (80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b6d2dd03a0b9204b
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-81087838837 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81087838836 rfl
  have hBridge11 : q11EdgeS004G008082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-81087838837 : Int) * (8931327020525255081415063643776172072450595340040328548669151945755086796971291562030143979556222243820127140257804082812413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-724222006040895275130099994650620219111654162577893374435014303810853444465754629897638303550160772087440988766074512098613547047083681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanH0) = N3.frac (-724222006040895275130099994650620219111654162577893374435014303810853444465754629897638303550160772087440988766074512098613547047083681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G008082P03AtanDown) = N3.frac (81087838837) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-81087838837) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (81087838837 : Int) * (80810670172333616866311317694820618294424931795634085168983378420995439946730198966372557880321364589837907276204141353208450088081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6552762599244151340652757103906720645883022685039093718406456100533461771512370238906161955898953145628694833166191059160933893608870582601797 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G008082P03AtanDown) * q11EdgeS004G008082P03AtanP6) = N3.frac (6552762599244151340652757103906720645883022685039093718406456100533461771512370238906161955898953145628694833166191059160933893608870582601797) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6552762599244151340652757103906720645883022685039093718406456100533461771512370238906161955898953145628694833166191059160933893608870582601797 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6552762599244151340652757103906720645883022685039093718406456100533461771512370238906161955898953145628694833166191059160933893608870582601797 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G008082P03AtanDown) * q11EdgeS004G008082P03AtanP6) / (13 : Rat)) = N3.frac (6552762599244151340652757103906720645883022685039093718406456100533461771512370238906161955898953145628694833166191059160933893608870582601797) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-724222006040895275130099994650620219111654162577893374435014303810853444465754629897638303550160772087440988766074512098613547047083681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6552762599244151340652757103906720645883022685039093718406456100533461771512370238906161955898953145628694833166191059160933893608870582601797 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanH0) - (((-q11EdgeS004G008082P03AtanDown) * q11EdgeS004G008082P03AtanP6) / (13 : Rat))) = N3.frac (-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-724222006040895275130099994650620219111654162577893374435014303810853444465754629897638303550160772087440988766074512098613547047083681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6552762599244151340652757103906720645883022685039093718406456100533461771512370238906161955898953145628694833166191059160933893608870582601797 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11381898869067200438816684440270729045191594485298055844526149092108262267934263641376210708320283932453173714904781746124879359411497438444661380362032458453523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanH0) + (((-q11EdgeS004G008082P03AtanDown) * q11EdgeS004G008082P03AtanP6) / (13 : Rat))) = N3.frac (-11381898869067200438816684440270729045191594485298055844526149092108262267934263641376210708320283932453173714904781746124879359411497438444661380362032458453523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-20271959709 : Int) * 1099511627776 - (-81087838837 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G008082P03AtanUp - q11EdgeS004G008082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11381898869067200438816684440270729045191594485298055844526149092108262267934263641376210708320283932453173714904781746124879359411497438444661380362032458453523 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanH0) + (((-q11EdgeS004G008082P03AtanDown) * q11EdgeS004G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P03AtanUp - q11EdgeS004G008082P03AtanDown)) = N3.frac (-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G008082P03AtanSeries.lo = N3.frac (-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eb1d792fc3f807a
  have hBridge53 : q11EdgeS004G008082P03AtanSeries.hi = N3.frac (-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39211be31edf7b20
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanH0) - (((-q11EdgeS004G008082P03AtanDown) * q11EdgeS004G008082P03AtanP6) / (13 : Rat))) = q11EdgeS004G008082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G008082P03AtanDown * q11EdgeS004G008082P03AtanH0) + (((-q11EdgeS004G008082P03AtanDown) * q11EdgeS004G008082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G008082P03AtanUp - q11EdgeS004G008082P03AtanDown)) = q11EdgeS004G008082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5506589e5946cea1 : q11EdgeS004G008082P03AtanShifted.lo = N3.frac (5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ed9291f648fdcac : q11EdgeS004G008082P03AtanShifted.hi = N3.frac (1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanShifted_exact : atanS q11EdgeS004G008082P03AtanReduced = q11EdgeS004G008082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G008082P03AtanReduced q11EdgeS004G008082P03AtanRatio q11EdgeS004G008082P03AtanIndex q11EdgeS004G008082P03AtanSeries q11EdgeS004G008082P03AtanShifted
    q11EdgeS004G008082P03AtanIndex_exact q11EdgeS004G008082P03AtanRatio_exact q11EdgeS004G008082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G008082P03AtanSeries.lo = N3.frac (-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9eb1d792fc3f807a
  have hBridge9 : q11EdgeS004G008082P03AtanSeries.hi = N3.frac (-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39211be31edf7b20
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11381898869067245849461497202239519768798324558872131813873356413027730824675040338266287289046039552155528094650080952980073201115537423716544089835169888906733 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G008082P03AtanSeries.lo) = N3.frac (5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11381898868926581275367700570208144997975561309055610241189805466617811542687938771401074365961964744040678719063887342012515598083171984380187839550410617475603 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G008082P03AtanSeries.hi) = N3.frac (1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G008082P03AtanShifted.lo = N3.frac (5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5506589e5946cea1
  have hBridge21 : q11EdgeS004G008082P03AtanShifted.hi = N3.frac (1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ed9291f648fdcac
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G008082P03AtanSeries.lo) = q11EdgeS004G008082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G008082P03AtanSeries.hi) = q11EdgeS004G008082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G008082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e8f640489e62bbd6 : q11EdgeS004G008082P03AtanPositive.lo = N3.frac (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_71617e5fb5222546 : q11EdgeS004G008082P03AtanPositive.hi = N3.frac (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G008082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G008082P03AtanPositive_exact : atanP q11EdgeS004G008082P03AtanMagnitude = q11EdgeS004G008082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G008082P03AtanMagnitude q11EdgeS004G008082P03AtanReduced q11EdgeS004G008082P03AtanShifted q11EdgeS004G008082P03AtanPositive
    q11EdgeS004G008082P03AtanReduced_exact q11EdgeS004G008082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P03AtanMagnitude = N3.frac (33368766707564807751) (13717640654687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13717640654687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13717640654687499999 rfl
  have hInt7 : (1 : Int) * 13717640654687500000 < (33368766707564807751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19651126052877307750 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G008082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G008082P03AtanShifted.lo = N3.frac (5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5506589e5946cea1
  have hBridge24 : q11EdgeS004G008082P03AtanShifted.hi = N3.frac (1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ed9291f648fdcac
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1150203193100303806381432839086889956006289383439179951719421707375670097420936028647351563563973426623024274530814518324502481298456709947685796554848508347284547032328220281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P03AtanShifted.hi) = N3.frac (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5751015965488104212738271426829058618291292354191994247559329510564817001876123665678171762118406436270183120673005771365131562451824864153264213576827867974921547021517100963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P03AtanShifted.lo) = N3.frac (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G008082P03AtanPositive.lo = N3.frac (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8f640489e62bbd6
  have hBridge46 : q11EdgeS004G008082P03AtanPositive.hi = N3.frac (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71617e5fb5222546
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G008082P03AtanShifted.hi) = q11EdgeS004G008082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G008082P03AtanShifted.lo) = q11EdgeS004G008082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G008082P03AtanValue_exact : atanI q11EdgeS004G008082P03AtanArgument = q11EdgeS004G008082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G008082P03AtanArgument q11EdgeS004G008082P03AtanMagnitude q11EdgeS004G008082P03AtanPositive q11EdgeS004G008082P03AtanValue
    q11EdgeS004G008082P03AtanMagnitude_exact q11EdgeS004G008082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P03AtanArgument = N3.frac (33368766707564807751) (13717640654687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (13717640654687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13717640654687499999 rfl
  have hInt7 : (0 : Int) * 13717640654687500000 ≤ (33368766707564807751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33368766707564807751 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G008082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G008082P03AtanPositive.lo = N3.frac (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e8f640489e62bbd6
  have hBridge10 : q11EdgeS004G008082P03AtanPositive.hi = N3.frac (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_71617e5fb5222546
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1298264195821 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1844052136222093166726904256183839852088762639068809319194562511885766554159163067114945803477751486472958416154369190161985877009714741274989192629324296634081172486331826176 rfl
  have hInt13 : (3482071402591795579613160886486189735379597179347205359858134757958853333416004301874369625976004043674311090668756100557543361793489709133734957840874480481412436914100982151 : Int) * 1099511627776 < ((1298264195821 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1104945462431541043967978341688144224143210180211387749650934681632040383021808239379392222698655568704275397576149677810217949412473409326754477875944541765918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G008082P03AtanPositive.lo) = N3.frac (1298264195821) 1099511627776 := root129_rdn_cert (1298264195821 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1298264195823 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9225022429613699003148366371160598021028066918502816183094799368981796031400816840930363622780522140609364750463749688029207930689501948570876940793000891005000089241839992831 rfl
  have hInt17 : (17410357012972392717308422141002680693905512524686731912234252136589805079029715416768379359011005197878852155979257499424528498351170202953144654062341779933606964473260632157 : Int) * 1099511627776 ≤ (1298264195823 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5519965563654472050326046618199322360131797177898169161132686598607238654504039691541326508101513135276804318188844651831811201421438804437841411733343300994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G008082P03AtanPositive.hi) = N3.frac (1298264195823) 1099511627776 := root129_rup_cert (1298264195823 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G008082P03AtanValue.lo = N3.frac (1298264195821) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G008082P03AtanValue.hi = N3.frac (1298264195823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1298264195821 : Int) * 1099511627776 = (1298264195821 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G008082P03AtanPositive.lo) = q11EdgeS004G008082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1298264195823 : Int) * 1099511627776 = (1298264195823 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G008082P03AtanPositive.hi) = q11EdgeS004G008082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G008082P03 : EV := ⟨⟨((15762918815 : Rat) / 1099511627776), ((7881459557 : Rat) / 549755813888)⟩, ⟨((287949726925 : Rat) / 549755813888), ((71987431755 : Rat) / 137438953472)⟩, ⟨((1298264195821 : Rat) / 1099511627776), ((1298264195823 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G008082P03AtU_exact : edge q11EdgeS004G008082P03U q11EdgeS004G008082Y = q11EdgeS004G008082P03 := by
  refine q11Edge082_exact q11EdgeS004G008082P03U q11EdgeS004G008082Y q11EdgeS004G008082P03LogArgument q11EdgeS004G008082P03AtanArgument q11EdgeS004G008082P03LogValue q11EdgeS004G008082P03AtanValue q11EdgeS004G008082P03
    q11EdgeS004G008082P03LogArgument_exact q11EdgeS004G008082P03AtanArgument_exact q11EdgeS004G008082P03LogValue_exact q11EdgeS004G008082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G008082P03U = N3.frac (33368766707564807751) (21368455937093901250) := rfl
  have hBridge5 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := rfl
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
  have hInt17 : 0 < (21368455937093901250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21368455937093901249 rfl
  have hInt18 : (0 : Int) * 21368455937093901250 ≤ (33368766707564807751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33368766707564807751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G008082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17094764749675121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17094764749675120 rfl
  have hInt22 : (0 : Int) * 17094764749675121 ≤ (10974112523750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10974112523750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G008082P03LogValue.lo = N3.frac (287949726925) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G008082P03LogValue.hi = N3.frac (71987431755) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (287949726925 : Int) * (549755813888 : Int) = (287949726925 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.lo) = N3.frac (287949726925) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (71987431755 : Int) * (137438953472 : Int) = (71987431755 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.hi) = N3.frac (71987431755) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G008082P03AtanValue.lo = N3.frac (1298264195821) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G008082P03AtanValue.hi = N3.frac (1298264195823) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((287949726925 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-261806086963 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.lo) - (1 : Rat)) = N3.frac (-261806086963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21368455937093901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11747432885226923411174850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33368766707564807751 : Int) * (-261806086963 : Int) * (11747432885226923411174850560000 : Int) = (-8736146238488771248016682450213 : Int) * 21368455937093901250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.lo) - (1 : Rat))) = N3.frac (-8736146238488771248016682450213) (11747432885226923411174850560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10974112523750000 : Int) * (1298264195821 : Int) * (1174743288522692341117485056 : Int) = (890456085655966157078046875 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G008082Y * q11EdgeS004G008082P03AtanValue.lo) = N3.frac (890456085655966157078046875) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11747432885226923411174850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11747432885226923411174850560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8736146238488771248016682450213 : Int) * 1174743288522692341117485056 + (890456085655966157078046875 : Int) * 11747432885226923411174850560000) * (11747432885226923411174850560000 : Int) = (168414618070890322763786299787 : Int) * 11747432885226923411174850560000 * 1174743288522692341117485056 := rfl
  have hBridge57 : ((q11EdgeS004G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P03AtanValue.lo)) = N3.frac (168414618070890322763786299787) (11747432885226923411174850560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((71987431755 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-65451521717 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.hi) - (1 : Rat)) = N3.frac (-65451521717) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21368455937093901250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2936858221306730852793712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (33368766707564807751 : Int) * (-65451521717 : Int) * (2936858221306730852793712640000 : Int) = (-2184036558829684602699506428467 : Int) * 21368455937093901250 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2184036558829684602699506428467) (2936858221306730852793712640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17094764749675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10974112523750000 : Int) * (1298264195823 : Int) * (1174743288522692341117485056 : Int) = (890456085657337921143515625 : Int) * 17094764749675121 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G008082Y * q11EdgeS004G008082P03AtanValue.hi) = N3.frac (890456085657337921143515625) (1174743288522692341117485056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2936858221306730852793712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1174743288522692341117485056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2936858221306730852793712640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2184036558829684602699506428467 : Int) * 1174743288522692341117485056 + (890456085657337921143515625 : Int) * 2936858221306730852793712640000) * (2936858221306730852793712640000 : Int) = (42103655313660200159282634033 : Int) * 2936858221306730852793712640000 * 1174743288522692341117485056 := rfl
  have hBridge77 : ((q11EdgeS004G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P03AtanValue.hi)) = N3.frac (42103655313660200159282634033) (2936858221306730852793712640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11747432885226923411174850560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (15762918815 : Int) * 11747432885226923411174850560000 ≤ (168414618070890322763786299787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1904757161004668476775005683712 rfl
  have hInt80 : (168414618070890322763786299787 : Int) * 1099511627776 < ((15762918815 : Int)+1) * 11747432885226923411174850560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9842675724222254934399844876287 rfl
  have hBridge81 : (rdn ((q11EdgeS004G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P03AtanValue.lo))) = N3.frac (15762918815) 1099511627776 := root129_rdn_cert (15762918815 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2936858221306730852793712640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((15762919114 : Int)-1) * 2936858221306730852793712640000 < (42103655313660200159282634033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435106930630021002787037380607 rfl
  have hInt84 : (42103655313660200159282634033 : Int) * 1099511627776 ≤ (15762919114 : Int) * 2936858221306730852793712640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2501751290676709850006675259392 rfl
  have hBridge85 : (rup ((q11EdgeS004G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P03AtanValue.hi))) = N3.frac (15762919114) 1099511627776 := root129_rup_cert (15762919114 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G008082P03.g.lo = N3.frac (15762918815) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15762918815 : Int) * 1099511627776 = (15762918815 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P03AtanValue.lo))) = q11EdgeS004G008082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G008082P03.g.hi = N3.frac (7881459557) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (15762919114 : Int) * 549755813888 = (7881459557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G008082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G008082Y * q11EdgeS004G008082P03AtanValue.hi))) = q11EdgeS004G008082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G008082P03.l.lo = N3.frac (287949726925) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (287949726925 : Int) * 549755813888 = (287949726925 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.lo) = q11EdgeS004G008082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G008082P03.l.hi = N3.frac (71987431755) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (71987431755 : Int) * 137438953472 = (71987431755 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G008082P03LogValue.hi) = q11EdgeS004G008082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G008082P03.a.lo = N3.frac (1298264195821) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1298264195821 : Int) * 1099511627776 = (1298264195821 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G008082P03AtanValue.lo = q11EdgeS004G008082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G008082P03.a.hi = N3.frac (1298264195823) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1298264195823 : Int) * 1099511627776 = (1298264195823 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G008082P03AtanValue.hi = q11EdgeS004G008082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G008082P03_exact : edge (q11EdgeS004G008082X - pinnedEdge 3) q11EdgeS004G008082Y = q11EdgeS004G008082P03 := by
  rw [q11EdgeS004G008082P03U_exact]
  exact q11EdgeS004G008082P03AtU_exact

end Li2Lean.P0.Q11Data
end
