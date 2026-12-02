/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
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
def q11EdgeS002G012082P03U : Rat := ((555464050252944229719 : Rat) / 314078237547801561250)
def q11EdgeS002G012082P03LogArgument : Rat := ((311126697224788529888899549748138242818961 : Rat) / 98645139301133266466581583007937501562500)
def q11EdgeS002G012082P03AtanArgument : Rat := ((555464050252944229719 : Rat) / 50856524668750000000)
theorem q11EdgeS002G012082P03U_exact : q11EdgeS002G012082X - pinnedEdge 3 = q11EdgeS002G012082P03U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (314078237547801561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 32 - (20 : Int) * 1256312950191206245000) * (314078237547801561250 : Int) = (555464050252944229719 : Int) * 1256312950191206245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G012082X - pinnedEdge 3) = N3.frac (555464050252944229719) (314078237547801561250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082P03U = N3.frac (555464050252944229719) (314078237547801561250) := rfl
  have hInt9 : (314078237547801561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (314078237547801561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (555464050252944229719 : Int) * 314078237547801561250 = (555464050252944229719 : Int) * 314078237547801561250 := rfl
  have hBridge12 : (q11EdgeS002G012082X - pinnedEdge 3) = q11EdgeS002G012082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082P03LogArgument_exact : q11EdgeS002G012082P03U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082P03LogArgument := by
  have hBridge1 : q11EdgeS002G012082P03U = N3.frac (555464050252944229719) (314078237547801561250) := rfl
  have hInt2 : (314078237547801561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314078237547801561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98645139301133266466581583007937501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (555464050252944229719 : Int) * (555464050252944229719 : Int) * (98645139301133266466581583007937501562500 : Int) = (308540311123405352591672987248138242818961 : Int) * 314078237547801561250 * 314078237547801561250 := rfl
  have hBridge6 : (q11EdgeS002G012082P03U * q11EdgeS002G012082P03U) = N3.frac (308540311123405352591672987248138242818961) (98645139301133266466581583007937501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03U ^ 2) = (q11EdgeS002G012082P03U * q11EdgeS002G012082P03U) := pow_two q11EdgeS002G012082P03U
  have hBridge8 : (q11EdgeS002G012082P03U ^ 2) = N3.frac (308540311123405352591672987248138242818961) (98645139301133266466581583007937501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (98645139301133266466581583007937501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98645139301133266466581583007937501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((308540311123405352591672987248138242818961 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 98645139301133266466581583007937501562500) * (98645139301133266466581583007937501562500 : Int) = (311126697224788529888899549748138242818961 : Int) * 98645139301133266466581583007937501562500 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082P03U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (311126697224788529888899549748138242818961) (98645139301133266466581583007937501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082P03LogArgument = N3.frac (311126697224788529888899549748138242818961) (98645139301133266466581583007937501562500) := rfl
  have hInt23 : (98645139301133266466581583007937501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98645139301133266466581583007937501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311126697224788529888899549748138242818961 : Int) * 98645139301133266466581583007937501562500 = (311126697224788529888899549748138242818961 : Int) * 98645139301133266466581583007937501562500 := rfl
  have hBridge26 : ((q11EdgeS002G012082P03U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082P03AtanArgument_exact : q11EdgeS002G012082P03U / q11EdgeS002G012082Y = q11EdgeS002G012082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G012082P03U = N3.frac (555464050252944229719) (314078237547801561250) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (314078237547801561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50856524668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (555464050252944229719 : Int) * 251262590038241249 * (50856524668750000000 : Int) = (555464050252944229719 : Int) * 314078237547801561250 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082P03U / q11EdgeS002G012082Y) = N3.frac (555464050252944229719) (50856524668750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082P03AtanArgument = N3.frac (555464050252944229719) (50856524668750000000) := rfl
  have hInt10 : (50856524668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (50856524668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (555464050252944229719 : Int) * 50856524668750000000 = (555464050252944229719 : Int) * 50856524668750000000 := rfl
  have hBridge13 : (q11EdgeS002G012082P03U / q11EdgeS002G012082Y) = q11EdgeS002G012082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082P03LogK : Int := 2
def q11EdgeS002G012082P03LogDown : Rat := ((433482358753 : Rat) / 549755813888)
def q11EdgeS002G012082P03LogUp : Rat := ((866964717507 : Rat) / 1099511627776)
def q11EdgeS002G012082P03LogY : Rat := ((-116273455135 : Rat) / 983238172641)
theorem q11EdgeS002G012082P03LogK_exact : logRed q11EdgeS002G012082P03LogArgument = q11EdgeS002G012082P03LogK := by
  have hBridge1 : q11EdgeS002G012082P03LogArgument = N3.frac (311126697224788529888899549748138242818961) (98645139301133266466581583007937501562500) := rfl
  have hInt2 : (98645139301133266466581583007937501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (42423316542997872623348077726592036611641 : Int) * 311126697224788529888899549748138242818961 + (-133803109355972362330917855630582710077202 : Int) * 98645139301133266466581583007937501562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082P03LogArgument.num = (311126697224788529888899549748138242818961 : Int) ∧ q11EdgeS002G012082P03LogArgument.den = (98645139301133266466581583007937501562500 : Nat) := N3.canonical hInt2 (42423316542997872623348077726592036611641) (-133803109355972362330917855630582710077202) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 311126697224788529888899549748138242818961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (311126697224788529888899549748138242818961 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 311126697224788529888899549748138242818961 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98645139301133266466581583007937501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98645139301133266466581583007937501562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98645139301133266466581583007937501562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98645139301133266466581583007937501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197290278602266532933163166015875003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (311126697224788529888899549748138242818961 : Int) * 1 * (197290278602266532933163166015875003125000 : Int) = (311126697224788529888899549748138242818961 : Int) * 98645139301133266466581583007937501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G012082P03LogArgument / pow2z (1 : Int)) = N3.frac (311126697224788529888899549748138242818961) (197290278602266532933163166015875003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (197290278602266532933163166015875003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197290278602266532933163166015875003124999 rfl
  have hInt41 : (4 : Int) * 197290278602266532933163166015875003125000 < (311126697224788529888899549748138242818961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144218977265299457934045985180914715956882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G012082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G012082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 311126697224788529888899549748138242818961 : Int) - (Nat.log2 98645139301133266466581583007937501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G012082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G012082P03LogDown_exact : rdn (q11EdgeS002G012082P03LogArgument / pow2z q11EdgeS002G012082P03LogK) = q11EdgeS002G012082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogArgument = N3.frac (311126697224788529888899549748138242818961) (98645139301133266466581583007937501562500) := rfl
  have hInt10 : (98645139301133266466581583007937501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311126697224788529888899549748138242818961 : Int) * 1 * (394580557204533065866326332031750006250000 : Int) = (311126697224788529888899549748138242818961 : Int) * 98645139301133266466581583007937501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P03LogArgument / pow2z q11EdgeS002G012082P03LogK) = N3.frac (311126697224788529888899549748138242818961) (394580557204533065866326332031750006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394580557204533065866326332031750006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866964717506 : Int) * 394580557204533065866326332031750006250000 ≤ (311126697224788529888899549748138242818961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9855764082272769013666996007167574560736 rfl
  have hInt18 : (311126697224788529888899549748138242818961 : Int) * 1099511627776 < ((866964717506 : Int)+1) * 394580557204533065866326332031750006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384724793122260296852659336024582431689263 rfl
  have hBridge19 : (rdn (q11EdgeS002G012082P03LogArgument / pow2z q11EdgeS002G012082P03LogK)) = N3.frac (866964717506) 1099511627776 := root129_rdn_cert (866964717506 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P03LogDown = N3.frac (433482358753) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866964717506 : Int) * 549755813888 = (433482358753 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G012082P03LogArgument / pow2z q11EdgeS002G012082P03LogK)) = q11EdgeS002G012082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P03LogUp_exact : rup (q11EdgeS002G012082P03LogArgument / pow2z q11EdgeS002G012082P03LogK) = q11EdgeS002G012082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogArgument = N3.frac (311126697224788529888899549748138242818961) (98645139301133266466581583007937501562500) := rfl
  have hInt10 : (98645139301133266466581583007937501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (311126697224788529888899549748138242818961 : Int) * 1 * (394580557204533065866326332031750006250000 : Int) = (311126697224788529888899549748138242818961 : Int) * 98645139301133266466581583007937501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P03LogArgument / pow2z q11EdgeS002G012082P03LogK) = N3.frac (311126697224788529888899549748138242818961) (394580557204533065866326332031750006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (394580557204533065866326332031750006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866964717507 : Int)-1) * 394580557204533065866326332031750006250000 < (311126697224788529888899549748138242818961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9855764082272769013666996007167574560735 rfl
  have hInt18 : (311126697224788529888899549748138242818961 : Int) * 1099511627776 ≤ (866964717507 : Int) * 394580557204533065866326332031750006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384724793122260296852659336024582431689264 rfl
  have hBridge19 : (rup (q11EdgeS002G012082P03LogArgument / pow2z q11EdgeS002G012082P03LogK)) = N3.frac (866964717507) 1099511627776 := root129_rup_cert (866964717507 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G012082P03LogUp = N3.frac (866964717507) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866964717507 : Int) * 1099511627776 = (866964717507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G012082P03LogArgument / pow2z q11EdgeS002G012082P03LogK)) = q11EdgeS002G012082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G012082P03LogY_exact : logCoordinate q11EdgeS002G012082P03LogDown = q11EdgeS002G012082P03LogY := by
  have hBridge1 : q11EdgeS002G012082P03LogDown = N3.frac (433482358753) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((433482358753 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-116273455135 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082P03LogDown - (1 : Rat)) = N3.frac (-116273455135) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((433482358753 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983238172641 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082P03LogDown + (1 : Rat)) = N3.frac (983238172641) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-116273455135 : Int) * 549755813888 * (983238172641 : Int) = (-116273455135 : Int) * 549755813888 * (983238172641 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082P03LogDown - (1 : Rat)) / (q11EdgeS002G012082P03LogDown + (1 : Rat))) = N3.frac (-116273455135) (983238172641) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082P03LogDown = ((q11EdgeS002G012082P03LogDown - (1 : Rat)) / (q11EdgeS002G012082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082P03LogDown = N3.frac (-116273455135) (983238172641) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt23 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-116273455135 : Int) * 983238172641 = (-116273455135 : Int) * 983238172641 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082P03LogDown = q11EdgeS002G012082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082P03LogH0 : Rat := ((65330330888440035237017193407169308824488605941433088952601522957091884565225626196227278401703903766628497850750779466652 : Rat) / 65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877)
def q11EdgeS002G012082P03LogH1 : Rat := ((22610210997922408577336802880020675710343701304559164812478449144006698322580492036317357769619279 : Rat) / 67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917)
def q11EdgeS002G012082P03LogH2 : Rat := ((70275985065668126896156241161661453708064091734709976094725283546646977632 : Rat) / 347866906759208357592241556266533981941385826130011603919016268388525038785)
def q11EdgeS002G012082P03LogH3 : Rat := ((10393917868776859157900975393175883745335455110071 : Rat) / 71965715753082830181890254156353456866477637800397)
def q11EdgeS002G012082P03LogH4 : Rat := ((1195111776982646650097524 : Rat) / 10634330345522542130063691)
def q11EdgeS002G012082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P03LogP1 : Rat := ((13519516369030857868225 : Rat) / 966757304138412920914881)
def q11EdgeS002G012082P03LogP2 : Rat := ((182777322852493311070161617158081391464650625 : Rat) / 934619685104971820544029274757837102162047244161)
def q11EdgeS002G012082P03LogP3 : Rat := ((2471061008191921210019159410349889613452357984125221453731913890625 : Rat) / 903550407166774954785043003289698654393209938000030140049392904905259841)
def q11EdgeS002G012082P03LogP4 : Rat := ((33407549749124573567379034402054074417222081962863982639468248707521365473938953312890625 : Rat) / 873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921)
def q11EdgeS002G012082P03LogP5 : Rat := ((451653915682502401532204197926235686708984398902890246090593019976985592844837343082518456287164231100087890625 : Rat) / 844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401)
def q11EdgeS002G012082P03LogP6 : Rat := ((6106142506206474101409881254558986016247469919424008547937136812281502066565502350903306681123327256774176851245589099539824462890625 : Rat) / 816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281)
theorem q11EdgeS002G012082P03LogH6_exact : hsum (q11EdgeS002G012082P03LogY ^ 2) 6 0 = q11EdgeS002G012082P03LogH6 := by
  have hBridge1 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt2 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge6 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge8 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082P03LogH5_exact : hsum (q11EdgeS002G012082P03LogY ^ 2) 5 1 = q11EdgeS002G012082P03LogH5 := by
  have hBridge1 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt2 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge6 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge8 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13519516369030857868225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 966757304138412920914881 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH6)) = q11EdgeS002G012082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 5 0 q11EdgeS002G012082P03LogH6 q11EdgeS002G012082P03LogH5 q11EdgeS002G012082P03LogH6_exact hBridge32
theorem q11EdgeS002G012082P03LogH4_exact : hsum (q11EdgeS002G012082P03LogY ^ 2) 4 2 = q11EdgeS002G012082P03LogH4 := by
  have hBridge1 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt2 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge6 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge8 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogH4 = N3.frac (1195111776982646650097524) (10634330345522542130063691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10634330345522542130063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13519516369030857868225 : Int) * (1 : Int) * (10634330345522542130063691 : Int) = (13519516369030857868225 : Int) * 966757304138412920914881 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH5) = N3.frac (13519516369030857868225) (10634330345522542130063691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10634330345522542130063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10634330345522542130063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10634330345522542130063691 + (13519516369030857868225 : Int) * 9) * (10634330345522542130063691 : Int) = (1195111776982646650097524 : Int) * 9 * 10634330345522542130063691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH5)) = N3.frac (1195111776982646650097524) (10634330345522542130063691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10634330345522542130063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10634330345522542130063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1195111776982646650097524 : Int) * 10634330345522542130063691 = (1195111776982646650097524 : Int) * 10634330345522542130063691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH5)) = q11EdgeS002G012082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 4 1 q11EdgeS002G012082P03LogH5 q11EdgeS002G012082P03LogH4 q11EdgeS002G012082P03LogH5_exact hBridge32
theorem q11EdgeS002G012082P03LogH3_exact : hsum (q11EdgeS002G012082P03LogY ^ 2) 3 3 = q11EdgeS002G012082P03LogH3 := by
  have hBridge1 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt2 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge6 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge8 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogH3 = N3.frac (10393917868776859157900975393175883745335455110071) (71965715753082830181890254156353456866477637800397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P03LogH4 = N3.frac (1195111776982646650097524) (10634330345522542130063691) := rfl
  have hInt19 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10634330345522542130063691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10280816536154690025984322022336208123782519685771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13519516369030857868225 : Int) * (1195111776982646650097524 : Int) * (10280816536154690025984322022336208123782519685771 : Int) = (16157333231738447416664767262810803078990774900 : Int) * 966757304138412920914881 * 10634330345522542130063691 := rfl
  have hBridge23 : ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH4) = N3.frac (16157333231738447416664767262810803078990774900) (10280816536154690025984322022336208123782519685771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10280816536154690025984322022336208123782519685771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71965715753082830181890254156353456866477637800397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10280816536154690025984322022336208123782519685771 + (16157333231738447416664767262810803078990774900 : Int) * 7) * (71965715753082830181890254156353456866477637800397 : Int) = (10393917868776859157900975393175883745335455110071 : Int) * 7 * 10280816536154690025984322022336208123782519685771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH4)) = N3.frac (10393917868776859157900975393175883745335455110071) (71965715753082830181890254156353456866477637800397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71965715753082830181890254156353456866477637800397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71965715753082830181890254156353456866477637800397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10393917868776859157900975393175883745335455110071 : Int) * 71965715753082830181890254156353456866477637800397 = (10393917868776859157900975393175883745335455110071 : Int) * 71965715753082830181890254156353456866477637800397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH4)) = q11EdgeS002G012082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 3 2 q11EdgeS002G012082P03LogH4 q11EdgeS002G012082P03LogH3 q11EdgeS002G012082P03LogH4_exact hBridge32
theorem q11EdgeS002G012082P03LogH2_exact : hsum (q11EdgeS002G012082P03LogY ^ 2) 2 4 = q11EdgeS002G012082P03LogH2 := by
  have hBridge1 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt2 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge6 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge8 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogH2 = N3.frac (70275985065668126896156241161661453708064091734709976094725283546646977632) (347866906759208357592241556266533981941385826130011603919016268388525038785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P03LogH3 = N3.frac (10393917868776859157900975393175883745335455110071) (71965715753082830181890254156353456866477637800397) := rfl
  have hInt19 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71965715753082830181890254156353456866477637800397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69573381351841671518448311253306796388277165226002320783803253677705007757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13519516369030857868225 : Int) * (10393917868776859157900975393175883745335455110071 : Int) * (69573381351841671518448311253306796388277165226002320783803253677705007757 : Int) = (140520742765291075541585981670931463957385301741531062184405973788393975 : Int) * 966757304138412920914881 * 71965715753082830181890254156353456866477637800397 := rfl
  have hBridge23 : ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH3) = N3.frac (140520742765291075541585981670931463957385301741531062184405973788393975) (69573381351841671518448311253306796388277165226002320783803253677705007757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69573381351841671518448311253306796388277165226002320783803253677705007757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347866906759208357592241556266533981941385826130011603919016268388525038785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69573381351841671518448311253306796388277165226002320783803253677705007757 + (140520742765291075541585981670931463957385301741531062184405973788393975 : Int) * 5) * (347866906759208357592241556266533981941385826130011603919016268388525038785 : Int) = (70275985065668126896156241161661453708064091734709976094725283546646977632 : Int) * 5 * 69573381351841671518448311253306796388277165226002320783803253677705007757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH3)) = N3.frac (70275985065668126896156241161661453708064091734709976094725283546646977632) (347866906759208357592241556266533981941385826130011603919016268388525038785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347866906759208357592241556266533981941385826130011603919016268388525038785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347866906759208357592241556266533981941385826130011603919016268388525038785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70275985065668126896156241161661453708064091734709976094725283546646977632 : Int) * 347866906759208357592241556266533981941385826130011603919016268388525038785 = (70275985065668126896156241161661453708064091734709976094725283546646977632 : Int) * 347866906759208357592241556266533981941385826130011603919016268388525038785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH3)) = q11EdgeS002G012082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 2 3 q11EdgeS002G012082P03LogH3 q11EdgeS002G012082P03LogH2 q11EdgeS002G012082P03LogH3_exact hBridge32
theorem q11EdgeS002G012082P03LogH1_exact : hsum (q11EdgeS002G012082P03LogY ^ 2) 1 5 = q11EdgeS002G012082P03LogH1 := by
  have hBridge1 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt2 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge6 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge8 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogH1 = N3.frac (22610210997922408577336802880020675710343701304559164812478449144006698322580492036317357769619279) (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P03LogH2 = N3.frac (70275985065668126896156241161661453708064091734709976094725283546646977632) (347866906759208357592241556266533981941385826130011603919016268388525038785) := rfl
  have hInt19 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347866906759208357592241556266533981941385826130011603919016268388525038785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13519516369030857868225 : Int) * (70275985065668126896156241161661453708064091734709976094725283546646977632 : Int) * (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 : Int) = (190019466089013669716138384119587553238257221113822901328568231513596824415491810256872555708640 : Int) * 966757304138412920914881 * 347866906759208357592241556266533981941385826130011603919016268388525038785 := rfl
  have hBridge23 : ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH2) = N3.frac (190019466089013669716138384119587553238257221113822901328568231513596824415491810256872555708640) (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 + (190019466089013669716138384119587553238257221113822901328568231513596824415491810256872555708640 : Int) * 3) * (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 : Int) = (22610210997922408577336802880020675710343701304559164812478449144006698322580492036317357769619279 : Int) * 3 * 67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH2)) = N3.frac (22610210997922408577336802880020675710343701304559164812478449144006698322580492036317357769619279) (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22610210997922408577336802880020675710343701304559164812478449144006698322580492036317357769619279 : Int) * 67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 = (22610210997922408577336802880020675710343701304559164812478449144006698322580492036317357769619279 : Int) * 67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH2)) = q11EdgeS002G012082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 1 4 q11EdgeS002G012082P03LogH2 q11EdgeS002G012082P03LogH1 q11EdgeS002G012082P03LogH2_exact hBridge32
theorem q11EdgeS002G012082P03LogH0_exact : hsum (q11EdgeS002G012082P03LogY ^ 2) 0 6 = q11EdgeS002G012082P03LogH0 := by
  have hBridge1 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt2 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge6 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge8 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082P03LogH0 = N3.frac (65330330888440035237017193407169308824488605941433088952601522957091884565225626196227278401703903766628497850750779466652) (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082P03LogH1 = N3.frac (22610210997922408577336802880020675710343701304559164812478449144006698322580492036317357769619279) (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917) := rfl
  have hInt19 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13519516369030857868225 : Int) * (22610210997922408577336802880020675710343701304559164812478449144006698322580492036317357769619279 : Int) * (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 : Int) = (305679117693653530664724244395219937109146850899379527215586055961632113037109927150422178210409516278813042619801509775 : Int) * 966757304138412920914881 * 67260574595500184722861993487703264471316332250336025733449642737479304494495000678181455641731917 := rfl
  have hBridge23 : ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH1) = N3.frac (305679117693653530664724244395219937109146850899379527215586055961632113037109927150422178210409516278813042619801509775) (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 + (305679117693653530664724244395219937109146850899379527215586055961632113037109927150422178210409516278813042619801509775 : Int) * 1) * (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 : Int) = (65330330888440035237017193407169308824488605941433088952601522957091884565225626196227278401703903766628497850750779466652 : Int) * 1 * 65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH1)) = N3.frac (65330330888440035237017193407169308824488605941433088952601522957091884565225626196227278401703903766628497850750779466652) (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65330330888440035237017193407169308824488605941433088952601522957091884565225626196227278401703903766628497850750779466652 : Int) * 65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 = (65330330888440035237017193407169308824488605941433088952601522957091884565225626196227278401703903766628497850750779466652 : Int) * 65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082P03LogY ^ 2) * q11EdgeS002G012082P03LogH1)) = q11EdgeS002G012082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 0 5 q11EdgeS002G012082P03LogH1 q11EdgeS002G012082P03LogH0 q11EdgeS002G012082P03LogH1_exact hBridge32
theorem q11EdgeS002G012082P03LogP0_exact : (q11EdgeS002G012082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P03LogP0 := by
  have hBridge1 : q11EdgeS002G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082P03LogP1_exact : (q11EdgeS002G012082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P03LogP1 := by
  have hBridge1 : q11EdgeS002G012082P03LogP1 = N3.frac (13519516369030857868225) (966757304138412920914881) := rfl
  have hBridge2 : q11EdgeS002G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt4 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge8 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge10 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13519516369030857868225 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 1 * 966757304138412920914881 := rfl
  have hBridge15 : (q11EdgeS002G012082P03LogP0 * (q11EdgeS002G012082P03LogY ^ 2)) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13519516369030857868225 : Int) * 966757304138412920914881 = (13519516369030857868225 : Int) * 966757304138412920914881 := rfl
  have hBridge19 : (q11EdgeS002G012082P03LogP0 * (q11EdgeS002G012082P03LogY ^ 2)) = q11EdgeS002G012082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 0 q11EdgeS002G012082P03LogP0 q11EdgeS002G012082P03LogP1 q11EdgeS002G012082P03LogP0_exact hBridge19
theorem q11EdgeS002G012082P03LogP2_exact : (q11EdgeS002G012082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P03LogP2 := by
  have hBridge1 : q11EdgeS002G012082P03LogP2 = N3.frac (182777322852493311070161617158081391464650625) (934619685104971820544029274757837102162047244161) := rfl
  have hBridge2 : q11EdgeS002G012082P03LogP1 = N3.frac (13519516369030857868225) (966757304138412920914881) := rfl
  have hBridge3 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt4 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge8 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge10 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge9.trans hBridge8
  have hInt11 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (934619685104971820544029274757837102162047244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13519516369030857868225 : Int) * (13519516369030857868225 : Int) * (934619685104971820544029274757837102162047244161 : Int) = (182777322852493311070161617158081391464650625 : Int) * 966757304138412920914881 * 966757304138412920914881 := rfl
  have hBridge15 : (q11EdgeS002G012082P03LogP1 * (q11EdgeS002G012082P03LogY ^ 2)) = N3.frac (182777322852493311070161617158081391464650625) (934619685104971820544029274757837102162047244161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (934619685104971820544029274757837102162047244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (934619685104971820544029274757837102162047244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182777322852493311070161617158081391464650625 : Int) * 934619685104971820544029274757837102162047244161 = (182777322852493311070161617158081391464650625 : Int) * 934619685104971820544029274757837102162047244161 := rfl
  have hBridge19 : (q11EdgeS002G012082P03LogP1 * (q11EdgeS002G012082P03LogY ^ 2)) = q11EdgeS002G012082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 1 q11EdgeS002G012082P03LogP1 q11EdgeS002G012082P03LogP2 q11EdgeS002G012082P03LogP1_exact hBridge19
theorem q11EdgeS002G012082P03LogP3_exact : (q11EdgeS002G012082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P03LogP3 := by
  have hBridge1 : q11EdgeS002G012082P03LogP3 = N3.frac (2471061008191921210019159410349889613452357984125221453731913890625) (903550407166774954785043003289698654393209938000030140049392904905259841) := rfl
  have hBridge2 : q11EdgeS002G012082P03LogP2 = N3.frac (182777322852493311070161617158081391464650625) (934619685104971820544029274757837102162047244161) := rfl
  have hBridge3 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt4 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge8 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge10 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge9.trans hBridge8
  have hInt11 : (934619685104971820544029274757837102162047244161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (903550407166774954785043003289698654393209938000030140049392904905259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182777322852493311070161617158081391464650625 : Int) * (13519516369030857868225 : Int) * (903550407166774954785043003289698654393209938000030140049392904905259841 : Int) = (2471061008191921210019159410349889613452357984125221453731913890625 : Int) * 934619685104971820544029274757837102162047244161 * 966757304138412920914881 := rfl
  have hBridge15 : (q11EdgeS002G012082P03LogP2 * (q11EdgeS002G012082P03LogY ^ 2)) = N3.frac (2471061008191921210019159410349889613452357984125221453731913890625) (903550407166774954785043003289698654393209938000030140049392904905259841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (903550407166774954785043003289698654393209938000030140049392904905259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (903550407166774954785043003289698654393209938000030140049392904905259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2471061008191921210019159410349889613452357984125221453731913890625 : Int) * 903550407166774954785043003289698654393209938000030140049392904905259841 = (2471061008191921210019159410349889613452357984125221453731913890625 : Int) * 903550407166774954785043003289698654393209938000030140049392904905259841 := rfl
  have hBridge19 : (q11EdgeS002G012082P03LogP2 * (q11EdgeS002G012082P03LogY ^ 2)) = q11EdgeS002G012082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 2 q11EdgeS002G012082P03LogP2 q11EdgeS002G012082P03LogP3 q11EdgeS002G012082P03LogP2_exact hBridge19
theorem q11EdgeS002G012082P03LogP4_exact : (q11EdgeS002G012082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P03LogP4 := by
  have hBridge1 : q11EdgeS002G012082P03LogP4 = N3.frac (33407549749124573567379034402054074417222081962863982639468248707521365473938953312890625) (873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921) := rfl
  have hBridge2 : q11EdgeS002G012082P03LogP3 = N3.frac (2471061008191921210019159410349889613452357984125221453731913890625) (903550407166774954785043003289698654393209938000030140049392904905259841) := rfl
  have hBridge3 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt4 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge8 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge10 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge9.trans hBridge8
  have hInt11 : (903550407166774954785043003289698654393209938000030140049392904905259841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2471061008191921210019159410349889613452357984125221453731913890625 : Int) * (13519516369030857868225 : Int) * (873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921 : Int) = (33407549749124573567379034402054074417222081962863982639468248707521365473938953312890625 : Int) * 903550407166774954785043003289698654393209938000030140049392904905259841 * 966757304138412920914881 := rfl
  have hBridge15 : (q11EdgeS002G012082P03LogP3 * (q11EdgeS002G012082P03LogY ^ 2)) = N3.frac (33407549749124573567379034402054074417222081962863982639468248707521365473938953312890625) (873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33407549749124573567379034402054074417222081962863982639468248707521365473938953312890625 : Int) * 873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921 = (33407549749124573567379034402054074417222081962863982639468248707521365473938953312890625 : Int) * 873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921 := rfl
  have hBridge19 : (q11EdgeS002G012082P03LogP3 * (q11EdgeS002G012082P03LogY ^ 2)) = q11EdgeS002G012082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 3 q11EdgeS002G012082P03LogP3 q11EdgeS002G012082P03LogP4 q11EdgeS002G012082P03LogP3_exact hBridge19
theorem q11EdgeS002G012082P03LogP5_exact : (q11EdgeS002G012082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P03LogP5 := by
  have hBridge1 : q11EdgeS002G012082P03LogP5 = N3.frac (451653915682502401532204197926235686708984398902890246090593019976985592844837343082518456287164231100087890625) (844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401) := rfl
  have hBridge2 : q11EdgeS002G012082P03LogP4 = N3.frac (33407549749124573567379034402054074417222081962863982639468248707521365473938953312890625) (873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921) := rfl
  have hBridge3 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt4 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge8 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge10 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge9.trans hBridge8
  have hInt11 : (873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33407549749124573567379034402054074417222081962863982639468248707521365473938953312890625 : Int) * (13519516369030857868225 : Int) * (844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401 : Int) = (451653915682502401532204197926235686708984398902890246090593019976985592844837343082518456287164231100087890625 : Int) * 873513955785716684712493421918224213913199120134234100434410944642588370058376632184174748593921 * 966757304138412920914881 := rfl
  have hBridge15 : (q11EdgeS002G012082P03LogP4 * (q11EdgeS002G012082P03LogY ^ 2)) = N3.frac (451653915682502401532204197926235686708984398902890246090593019976985592844837343082518456287164231100087890625) (844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (451653915682502401532204197926235686708984398902890246090593019976985592844837343082518456287164231100087890625 : Int) * 844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401 = (451653915682502401532204197926235686708984398902890246090593019976985592844837343082518456287164231100087890625 : Int) * 844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401 := rfl
  have hBridge19 : (q11EdgeS002G012082P03LogP4 * (q11EdgeS002G012082P03LogY ^ 2)) = q11EdgeS002G012082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 4 q11EdgeS002G012082P03LogP4 q11EdgeS002G012082P03LogP5 q11EdgeS002G012082P03LogP4_exact hBridge19
theorem q11EdgeS002G012082P03LogP6_exact : (q11EdgeS002G012082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P03LogP6 := by
  have hBridge1 : q11EdgeS002G012082P03LogP6 = N3.frac (6106142506206474101409881254558986016247469919424008547937136812281502066565502350903306681123327256774176851245589099539824462890625) (816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281) := rfl
  have hBridge2 : q11EdgeS002G012082P03LogP5 = N3.frac (451653915682502401532204197926235686708984398902890246090593019976985592844837343082518456287164231100087890625) (844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401) := rfl
  have hBridge3 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hInt4 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge8 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge10 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge9.trans hBridge8
  have hInt11 : (844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (451653915682502401532204197926235686708984398902890246090593019976985592844837343082518456287164231100087890625 : Int) * (13519516369030857868225 : Int) * (816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281 : Int) = (6106142506206474101409881254558986016247469919424008547937136812281502066565502350903306681123327256774176851245589099539824462890625 : Int) * 844475997022680281900681417698364790745187780396541680849168011702990291586863847650348782123292133121424478027675038401 * 966757304138412920914881 := rfl
  have hBridge15 : (q11EdgeS002G012082P03LogP5 * (q11EdgeS002G012082P03LogY ^ 2)) = N3.frac (6106142506206474101409881254558986016247469919424008547937136812281502066565502350903306681123327256774176851245589099539824462890625) (816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6106142506206474101409881254558986016247469919424008547937136812281502066565502350903306681123327256774176851245589099539824462890625 : Int) * 816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281 = (6106142506206474101409881254558986016247469919424008547937136812281502066565502350903306681123327256774176851245589099539824462890625 : Int) * 816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281 := rfl
  have hBridge19 : (q11EdgeS002G012082P03LogP5 * (q11EdgeS002G012082P03LogY ^ 2)) = q11EdgeS002G012082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03LogY ^ 2) 5 q11EdgeS002G012082P03LogP5 q11EdgeS002G012082P03LogP6 q11EdgeS002G012082P03LogP5_exact hBridge19
def q11EdgeS002G012082P03LogPositive : QI := ⟨((1262977403235 : Rat) / 1099511627776), ((1262977403241 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P03LogPositive_exact : logPos q11EdgeS002G012082P03LogArgument q11EdgeS002G012082P03LogK = q11EdgeS002G012082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082P03LogArgument q11EdgeS002G012082P03LogK q11EdgeS002G012082P03LogDown q11EdgeS002G012082P03LogUp q11EdgeS002G012082P03LogY q11EdgeS002G012082P03LogH0 q11EdgeS002G012082P03LogP6 q11EdgeS002G012082P03LogPositive
    q11EdgeS002G012082P03LogDown_exact q11EdgeS002G012082P03LogUp_exact q11EdgeS002G012082P03LogY_exact q11EdgeS002G012082P03LogH0_exact q11EdgeS002G012082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P03LogDown = N3.frac (433482358753) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G012082P03LogUp = N3.frac (866964717507) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G012082P03LogY = N3.frac (-116273455135) (983238172641) := rfl
  have hBridge7 : q11EdgeS002G012082P03LogH0 = N3.frac (65330330888440035237017193407169308824488605941433088952601522957091884565225626196227278401703903766628497850750779466652) (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877) := rfl
  have hBridge8 : q11EdgeS002G012082P03LogP6 = N3.frac (6106142506206474101409881254558986016247469919424008547937136812281502066565502350903306681123327256774176851245589099539824462890625) (816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (433482358753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433482358752 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983238172641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983238172640 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-116273455135 : Int) * 1 < (0 : Int) * 983238172641 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116273455134 rfl
  have hBridge16 : q11EdgeS002G012082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082P03LogY) = N3.frac (116273455135) (983238172641) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116273455135) (983238172641))
  have hInt18 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-116273455135 : Int) * (65330330888440035237017193407169308824488605941433088952601522957091884565225626196227278401703903766628497850750779466652 : Int) * (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 : Int) = (-7596183297511737127269137728852118416953135512249914705934777321084095770067360828679313161503673362163436155061714682382040550658020 : Int) * 983238172641 * 65024651770746381706352469162774088887379459090533709425385936901130252452188516269076856223493494250349684808130977956877 := rfl
  have hBridge22 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0) = N3.frac (-7596183297511737127269137728852118416953135512249914705934777321084095770067360828679313161503673362163436155061714682382040550658020) (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7596183297511737127269137728852118416953135512249914705934777321084095770067360828679313161503673362163436155061714682382040550658020 : Int) * (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 : Int) = (-15192366595023474254538275457704236833906271024499829411869554642168191540134721657358626323007346724326872310123429364764081101316040 : Int) * 1 * 63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) = N3.frac (-15192366595023474254538275457704236833906271024499829411869554642168191540134721657358626323007346724326872310123429364764081101316040) (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (802718926479495686082430013504031485533973362074428635497222363094763934157394166464101467556225309061926793718985045076053224757915927048454701356494657121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116273455135 : Int) * (6106142506206474101409881254558986016247469919424008547937136812281502066565502350903306681123327256774176851245589099539824462890625 : Int) * (802718926479495686082430013504031485533973362074428635497222363094763934157394166464101467556225309061926793718985045076053224757915927048454701356494657121 : Int) = (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375 : Int) * 983238172641 * 816403338291244805574678291813372254308289555567432781056122331302033216620063113874550643018198795975204841313747064118195521662631907727345281 := rfl
  have hBridge32 : ((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) = N3.frac (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375) (802718926479495686082430013504031485533973362074428635497222363094763934157394166464101467556225309061926793718985045076053224757915927048454701356494657121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983238172641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-116273455135 : Int) * (-116273455135 : Int) * (966757304138412920914881 : Int) = (13519516369030857868225 : Int) * 983238172641 * 983238172641 := rfl
  have hBridge37 : (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) = N3.frac (13519516369030857868225) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082P03LogY ^ 2) = (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogY) := pow_two q11EdgeS002G012082P03LogY
  have hBridge39 : (q11EdgeS002G012082P03LogY ^ 2) = N3.frac (13519516369030857868225) (966757304138412920914881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 966757304138412920914881 - (13519516369030857868225 : Int) * 1) * (966757304138412920914881 : Int) = (953237787769382063046656 : Int) * 1 * 966757304138412920914881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2)) = N3.frac (953237787769382063046656) (966757304138412920914881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (802718926479495686082430013504031485533973362074428635497222363094763934157394166464101467556225309061926793718985045076053224757915927048454701356494657121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (966757304138412920914881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (791493387639691213246452831915214863944443127565476842447645578278088880183984400942348032704003983281531493993214308517207301092509506063968882499723984896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (953237787769382063046656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375 : Int) * 966757304138412920914881 * (791493387639691213246452831915214863944443127565476842447645578278088880183984400942348032704003983281531493993214308517207301092509506063968882499723984896 : Int) = (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375 : Int) * 802718926479495686082430013504031485533973362074428635497222363094763934157394166464101467556225309061926793718985045076053224757915927048454701356494657121 * (953237787769382063046656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))) = N3.frac (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375) (791493387639691213246452831915214863944443127565476842447645578278088880183984400942348032704003983281531493993214308517207301092509506063968882499723984896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (791493387639691213246452831915214863944443127565476842447645578278088880183984400942348032704003983281531493993214308517207301092509506063968882499723984896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375 : Int) * (395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448 : Int) = (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375 : Int) * 1 * 791493387639691213246452831915214863944443127565476842447645578278088880183984400942348032704003983281531493993214308517207301092509506063968882499723984896 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2)))) = N3.frac (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375) (395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G012082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G012082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G012082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G012082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((866964717507 : Int) * 549755813888 - (433482358753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G012082P03LogUp - q11EdgeS002G012082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866964717506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (433482358753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (866964717506 : Int) = (1 : Int) * 1099511627776 * (433482358753 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082P03LogUp - q11EdgeS002G012082P03LogDown) / q11EdgeS002G012082P03LogDown) = N3.frac (1) (866964717506) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (30472495424128111709988434028735772261861060411270858434234354763706421887083399436280399259104153356338962518738750877912481092061615983462801976239373418496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15192366595023474254538275457704236833906271024499829411869554642168191540134721657358626323007346724326872310123429364764081101316040 : Int) * 395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448 - (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375 : Int) * 63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157) * (30472495424128111709988434028735772261861060411270858434234354763706421887083399436280399259104153356338962518738750877912481092061615983462801976239373418496 : Int) = (-7240968962065486718523136056931644997162514974498627775073262071640073970410083949376849362862187435083660739715202814318900622076018991657919938019680502995 : Int) * 63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 * 395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) = N3.frac (-7240968962065486718523136056931644997162514974498627775073262071640073970410083949376849362862187435083660739715202814318900622076018991657919938019680502995) (30472495424128111709988434028735772261861060411270858434234354763706421887083399436280399259104153356338962518738750877912481092061615983462801976239373418496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30472495424128111709988434028735772261861060411270858434234354763706421887083399436280399259104153356338962518738750877912481092061615983462801976239373418496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14530418121398979048723427786224256640368013578067235200040032750943385070363712041988563184310986211938363322610259474712601228743370048266793239707648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7240968962065486718523136056931644997162514974498627775073262071640073970410083949376849362862187435083660739715202814318900622076018991657919938019680502995 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 30472495424128111709988434028735772261861060411270858434234354763706421887083399436280399259104153356338962518738750877912481092061615983462801976239373418496) * (14530418121398979048723427786224256640368013578067235200040032750943385070363712041988563184310986211938363322610259474712601228743370048266793239707648000000000000000000000 : Int) = (16690673643901340589726853380266029044686986882340392372689168479838557832119021506019381415675421759036473588444614740825696721695522904865085105903644415087811729581783057 : Int) * 30472495424128111709988434028735772261861060411270858434234354763706421887083399436280399259104153356338962518738750877912481092061615983462801976239373418496 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) + ((q11EdgeS002G012082P03LogK : Rat) * L2.lo)) = N3.frac (16690673643901340589726853380266029044686986882340392372689168479838557832119021506019381415675421759036473588444614740825696721695522904865085105903644415087811729581783057) (14530418121398979048723427786224256640368013578067235200040032750943385070363712041988563184310986211938363322610259474712601228743370048266793239707648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15192366595023474254538275457704236833906271024499829411869554642168191540134721657358626323007346724326872310123429364764081101316040 : Int) * 395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448 + (709982286743314925476821268297641774771242574733409522940425173943170147527213721136492656110738943192454876939859573031988828831688558349609375 : Int) * 63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157) * (10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832 : Int) = (-2413656320652049815454888519469404840614892713727952139521439001702416164540945248885886149935722522014202314154521587756720749276364237339279966677946886415 : Int) * 63934719783686037209616673241064298339930684203335380236827746734847039708612845957652227169172831579865664265997021464903993179202157 * 395746693819845606623226415957607431972221563782738421223822789139044440091992200471174016352001991640765746996607154258603650546254753031984441249861992448 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) = N3.frac (-2413656320652049815454888519469404840614892713727952139521439001702416164540945248885886149935722522014202314154521587756720749276364237339279966677946886415) (10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866964717506 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2413656320652049815454888519469404840614892713727952139521439001702416164540945248885886149935722522014202314154521587756720749276364237339279966677946886415 : Int) * 866964717506 + (1 : Int) * 10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832) * (10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832 : Int) = (-2413656320640333654151428008572460085062180629008882725993535886086975101841786259270487513438075498371187488724879388712634432389956870406608805859273500943 : Int) * 10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832 * 866964717506 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) + ((q11EdgeS002G012082P03LogUp - q11EdgeS002G012082P03LogDown) / q11EdgeS002G012082P03LogDown)) = N3.frac (-2413656320640333654151428008572460085062180629008882725993535886086975101841786259270487513438075498371187488724879388712634432389956870406608805859273500943) (10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4843472707132993016241142595408085546789337859355745066680010916981128356787904013996187728103662070646121107536753158237533742914456682755597746569216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2413656320640333654151428008572460085062180629008882725993535886086975101841786259270487513438075498371187488724879388712634432389956870406608805859273500943 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832) * (4843472707132993016241142595408085546789337859355745066680010916981128356787904013996187728103662070646121107536753158237533742914456682755597746569216000000000000000000000 : Int) = (5563557881323412255693538513532349953416085858313778191691432251935336052019955964165426483308262798253618515493484123205465758838786305296825002454443442745711032274305701 : Int) * 10157498474709370569996144676245257420620353470423619478078118254568807295694466478760133086368051118779654172912916959304160364020538661154267325413124472832 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) + ((q11EdgeS002G012082P03LogUp - q11EdgeS002G012082P03LogDown) / q11EdgeS002G012082P03LogDown)) + ((q11EdgeS002G012082P03LogK : Rat) * L2.hi)) = N3.frac (5563557881323412255693538513532349953416085858313778191691432251935336052019955964165426483308262798253618515493484123205465758838786305296825002454443442745711032274305701) (4843472707132993016241142595408085546789337859355745066680010916981128356787904013996187728103662070646121107536753158237533742914456682755597746569216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14530418121398979048723427786224256640368013578067235200040032750943385070363712041988563184310986211938363322610259474712601228743370048266793239707648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1262977403235 : Int) * 14530418121398979048723427786224256640368013578067235200040032750943385070363712041988563184310986211938363322610259474712601228743370048266793239707648000000000000000000000 ≤ (16690673643901340589726853380266029044686986882340392372689168479838557832119021506019381415675421759036473588444614740825696721695522904865085105903644415087811729581783057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 674822622266976201233153819284127824266543027456149920374187012870279689706226464074202117718847519298184364389916950379497997030576094271256634450008770292220718567391232 rfl
  have hInt115 : (16690673643901340589726853380266029044686986882340392372689168479838557832119021506019381415675421759036473588444614740825696721695522904865085105903644415087811729581783057 : Int) * 1099511627776 < ((1262977403235 : Int)+1) * 14530418121398979048723427786224256640368013578067235200040032750943385070363712041988563184310986211938363322610259474712601228743370048266793239707648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13855595499132002847490273966940128816101470550611085279665845738073105380657485577914361066592138692640178958220342524333103231712793953995536605257639229707779281432608767 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) + ((q11EdgeS002G012082P03LogK : Rat) * L2.lo))) = N3.frac (1262977403235) 1099511627776 := root129_rdn_cert (1262977403235 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4843472707132993016241142595408085546789337859355745066680010916981128356787904013996187728103662070646121107536753158237533742914456682755597746569216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1262977403241 : Int)-1) * 4843472707132993016241142595408085546789337859355745066680010916981128356787904013996187728103662070646121107536753158237533742914456682755597746569216000000000000000000000 < (5563557881323412255693538513532349953416085858313778191691432251935336052019955964165426483308262798253618515493484123205465758838786305296825002454443442745711032274305701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258293375017034020243668931224884969017118424295598094569956708923955956089805903609031379501318677052107575544609673086739458999619757316262414806355938443132646746750975 rfl
  have hInt119 : (5563557881323412255693538513532349953416085858313778191691432251935336052019955964165426483308262798253618515493484123205465758838786305296825002454443442745711032274305701 : Int) * 1099511627776 ≤ (1262977403241 : Int) * 4843472707132993016241142595408085546789337859355745066680010916981128356787904013996187728103662070646121107536753158237533742914456682755597746569216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3585179332115958995997473664183200577772219435060146972110054208057172400698098110387156348602343393594013531992143485150794283914836925439335331762860061556867353253249024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) + ((q11EdgeS002G012082P03LogUp - q11EdgeS002G012082P03LogDown) / q11EdgeS002G012082P03LogDown)) + ((q11EdgeS002G012082P03LogK : Rat) * L2.hi))) = N3.frac (1262977403241) 1099511627776 := root129_rup_cert (1262977403241 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082P03LogPositive.lo = N3.frac (1262977403235) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G012082P03LogPositive.hi = N3.frac (1262977403241) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1262977403235 : Int) * 1099511627776 = (1262977403235 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) + ((q11EdgeS002G012082P03LogK : Rat) * L2.lo))) = q11EdgeS002G012082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1262977403241 : Int) * 1099511627776 = (1262977403241 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082P03LogY * q11EdgeS002G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082P03LogY) * q11EdgeS002G012082P03LogP6) / ((1 : Rat) - (q11EdgeS002G012082P03LogY ^ 2))))) + ((q11EdgeS002G012082P03LogUp - q11EdgeS002G012082P03LogDown) / q11EdgeS002G012082P03LogDown)) + ((q11EdgeS002G012082P03LogK : Rat) * L2.hi))) = q11EdgeS002G012082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082P03LogValue : QI := ⟨((1262977403235 : Rat) / 1099511627776), ((1262977403241 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082P03LogValue_exact : logI q11EdgeS002G012082P03LogArgument = q11EdgeS002G012082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082P03LogArgument q11EdgeS002G012082P03LogK q11EdgeS002G012082P03LogPositive q11EdgeS002G012082P03LogValue q11EdgeS002G012082P03LogK_exact q11EdgeS002G012082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P03LogArgument = N3.frac (311126697224788529888899549748138242818961) (98645139301133266466581583007937501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98645139301133266466581583007937501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98645139301133266466581583007937501562499 rfl
  have hInt7 : (0 : Int) * 98645139301133266466581583007937501562500 < (311126697224788529888899549748138242818961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311126697224788529888899549748138242818960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P03LogPositive.lo = N3.frac (1262977403235) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G012082P03LogPositive.hi = N3.frac (1262977403241) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082P03LogValue.lo = N3.frac (1262977403235) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G012082P03LogValue.hi = N3.frac (1262977403241) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1262977403235 : Int) * 1099511627776 = (1262977403235 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G012082P03LogPositive.lo = q11EdgeS002G012082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1262977403241 : Int) * 1099511627776 = (1262977403241 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082P03LogPositive.hi = q11EdgeS002G012082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082P03AtanMagnitude : Rat := ((555464050252944229719 : Rat) / 50856524668750000000)
def q11EdgeS002G012082P03AtanReduced : Rat := ((50856524668750000000 : Rat) / 555464050252944229719)
def q11EdgeS002G012082P03AtanRatio : Rat := ((50856524668750000000 : Rat) / 555464050252944229719)
def q11EdgeS002G012082P03AtanDown : Rat := ((100667793345 : Rat) / 1099511627776)
def q11EdgeS002G012082P03AtanUp : Rat := ((50333896673 : Rat) / 549755813888)
def q11EdgeS002G012082P03AtanIndex : Nat := 0
theorem q11EdgeS002G012082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082P03AtanArgument = q11EdgeS002G012082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082P03AtanArgument = N3.frac (555464050252944229719) (50856524668750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (50856524668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50856524668749999999 rfl
  have hInt5 : (0 : Int) * 50856524668750000000 ≤ (555464050252944229719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555464050252944229719 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082P03AtanMagnitude = N3.frac (555464050252944229719) (50856524668750000000) := rfl
  have hInt8 : (50856524668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (50856524668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (555464050252944229719 : Int) * 50856524668750000000 = (555464050252944229719 : Int) * 50856524668750000000 := rfl
  have hBridge11 : q11EdgeS002G012082P03AtanArgument = q11EdgeS002G012082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082P03AtanMagnitude = q11EdgeS002G012082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G012082P03AtanMagnitude = N3.frac (555464050252944229719) (50856524668750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (50856524668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50856524668749999999 rfl
  have hInt5 : (1 : Int) * 50856524668750000000 < (555464050252944229719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504607525584194229718 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (50856524668750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 50856524668750000000 * (555464050252944229719 : Int) = (50856524668750000000 : Int) * 1 * (555464050252944229719 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082P03AtanMagnitude) = N3.frac (50856524668750000000) (555464050252944229719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082P03AtanReduced = N3.frac (50856524668750000000) (555464050252944229719) := rfl
  have hInt14 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (50856524668750000000 : Int) * 555464050252944229719 = (50856524668750000000 : Int) * 555464050252944229719 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082P03AtanMagnitude) = q11EdgeS002G012082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082P03AtanIndex_exact : atIdx q11EdgeS002G012082P03AtanReduced = q11EdgeS002G012082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G012082P03AtanReduced = N3.frac (50856524668750000000) (555464050252944229719) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (555464050252944229719 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 555464050252944229718 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (50856524668750000000 : Int) * 8 < (1 : Int) * 555464050252944229719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148611852902944229718 rfl
  have hBridge13 : q11EdgeS002G012082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G012082P03AtanIndex]
theorem q11EdgeS002G012082P03AtanRatio_exact : (q11EdgeS002G012082P03AtanReduced - (q11EdgeS002G012082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082P03AtanReduced * ((q11EdgeS002G012082P03AtanIndex : Rat) / 4)) = q11EdgeS002G012082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G012082P03AtanReduced = N3.frac (50856524668750000000) (555464050252944229719) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G012082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G012082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G012082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((50856524668750000000 : Int) * 1 - (0 : Int) * 555464050252944229719) * (555464050252944229719 : Int) = (50856524668750000000 : Int) * 555464050252944229719 * 1 := rfl
  have hBridge16 : (q11EdgeS002G012082P03AtanReduced - ((q11EdgeS002G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (50856524668750000000) (555464050252944229719) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50856524668750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 555464050252944229719 * 1 := rfl
  have hBridge22 : (q11EdgeS002G012082P03AtanReduced * ((q11EdgeS002G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082P03AtanReduced * ((q11EdgeS002G012082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (50856524668750000000 : Int) * 1 * (555464050252944229719 : Int) = (50856524668750000000 : Int) * 555464050252944229719 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P03AtanReduced - ((q11EdgeS002G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P03AtanReduced * ((q11EdgeS002G012082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (50856524668750000000) (555464050252944229719) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082P03AtanRatio = N3.frac (50856524668750000000) (555464050252944229719) := rfl
  have hInt35 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (555464050252944229719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (50856524668750000000 : Int) * 555464050252944229719 = (50856524668750000000 : Int) * 555464050252944229719 := rfl
  have hBridge38 : ((q11EdgeS002G012082P03AtanReduced - ((q11EdgeS002G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082P03AtanReduced * ((q11EdgeS002G012082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082P03AtanDown_exact : rdn q11EdgeS002G012082P03AtanRatio = q11EdgeS002G012082P03AtanDown := by
  have hBridge1 : q11EdgeS002G012082P03AtanRatio = N3.frac (50856524668750000000) (555464050252944229719) := rfl
  have hInt2 : 0 < (555464050252944229719 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100667793345 : Int) * 555464050252944229719 ≤ (50856524668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127527004037500579945 rfl
  have hInt4 : (50856524668750000000 : Int) * 1099511627776 < ((100667793345 : Int)+1) * 555464050252944229719 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427937046215443649773 rfl
  have hBridge5 : (rdn q11EdgeS002G012082P03AtanRatio) = N3.frac (100667793345) 1099511627776 := root129_rdn_cert (100667793345 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100667793345 : Int) * 1099511627776 = (100667793345 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082P03AtanRatio) = q11EdgeS002G012082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082P03AtanUp_exact : rup q11EdgeS002G012082P03AtanRatio = q11EdgeS002G012082P03AtanUp := by
  have hBridge1 : q11EdgeS002G012082P03AtanRatio = N3.frac (50856524668750000000) (555464050252944229719) := rfl
  have hInt2 : 0 < (555464050252944229719 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100667793346 : Int)-1) * 555464050252944229719 < (50856524668750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127527004037500579944 rfl
  have hInt4 : (50856524668750000000 : Int) * 1099511627776 ≤ (100667793346 : Int) * 555464050252944229719 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427937046215443649774 rfl
  have hBridge5 : (rup q11EdgeS002G012082P03AtanRatio) = N3.frac (100667793346) 1099511627776 := root129_rup_cert (100667793346 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082P03AtanUp = N3.frac (50333896673) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100667793346 : Int) * 549755813888 = (50333896673 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082P03AtanRatio) = q11EdgeS002G012082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082P03AtanH0 : Rat := ((28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711 : Rat) / (11 * 2 ^ 400))
def q11EdgeS002G012082P03AtanH1 : Rat := ((23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771 : Rat) / (33 * 2 ^ 320))
def q11EdgeS002G012082P03AtanH2 : Rat := ((19319700152756852070172517693437581537256445481397934482550864713725548411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G012082P03AtanH3 : Rat := ((15972420562821460829923935370656740610115617691911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G012082P03AtanH4 : Rat := ((13206977974208356285166711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G012082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082P03AtanP1 : Rat := ((10134004616951626289025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G012082P03AtanP2 : Rat := ((102698049576396877868278192872763492835450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G012082P03AtanP3 : Rat := ((1040742508559132968773611480661109266520580688873582053232366890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G012082P03AtanP4 : Rat := ((10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G012082P03AtanP5 : Rat := ((106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G012082P03AtanP6 : Rat := ((1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G012082P03AtanH6_exact : hsum (-q11EdgeS002G012082P03AtanDown ^ 2) 6 0 = q11EdgeS002G012082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge8 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (-10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082P03AtanH5_exact : hsum (-q11EdgeS002G012082P03AtanDown ^ 2) 5 1 = q11EdgeS002G012082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge8 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (-10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10134004616951626289025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH6)) = q11EdgeS002G012082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P03AtanDown ^ 2) 5 0 q11EdgeS002G012082P03AtanH6 q11EdgeS002G012082P03AtanH5 q11EdgeS002G012082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1a01ad8b83ed3971 : q11EdgeS002G012082P03AtanH4 = N3.frac (13206977974208356285166711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanH4_exact : hsum (-q11EdgeS002G012082P03AtanDown ^ 2) 4 2 = q11EdgeS002G012082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge8 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (-10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P03AtanH4 = N3.frac (13206977974208356285166711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a01ad8b83ed3971
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10134004616951626289025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10134004616951626289025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH5) = N3.frac (-10134004616951626289025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10134004616951626289025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13206977974208356285166711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH5)) = N3.frac (13206977974208356285166711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13206977974208356285166711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13206977974208356285166711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH5)) = q11EdgeS002G012082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P03AtanDown ^ 2) 4 1 q11EdgeS002G012082P03AtanH5 q11EdgeS002G012082P03AtanH4 q11EdgeS002G012082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5a8bff9a6d565a2b : q11EdgeS002G012082P03AtanH3 = N3.frac (15972420562821460829923935370656740610115617691911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanH3_exact : hsum (-q11EdgeS002G012082P03AtanDown ^ 2) 3 3 = q11EdgeS002G012082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge8 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (-10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P03AtanH3 = N3.frac (15972420562821460829923935370656740610115617691911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a8bff9a6d565a2b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P03AtanH4 = N3.frac (13206977974208356285166711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1a01ad8b83ed3971
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10134004616951626289025 : Int) * (13206977974208356285166711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-14871063974067324330942541317481800871377182975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH4) = N3.frac (-14871063974067324330942541317481800871377182975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-14871063974067324330942541317481800871377182975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15972420562821460829923935370656740610115617691911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH4)) = N3.frac (15972420562821460829923935370656740610115617691911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15972420562821460829923935370656740610115617691911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15972420562821460829923935370656740610115617691911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH4)) = q11EdgeS002G012082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P03AtanDown ^ 2) 3 2 q11EdgeS002G012082P03AtanH4 q11EdgeS002G012082P03AtanH3 q11EdgeS002G012082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_890463fbc1db0f96 : q11EdgeS002G012082P03AtanH2 = N3.frac (19319700152756852070172517693437581537256445481397934482550864713725548411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanH2_exact : hsum (-q11EdgeS002G012082P03AtanDown ^ 2) 2 4 = q11EdgeS002G012082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge8 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (-10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P03AtanH2 = N3.frac (19319700152756852070172517693437581537256445481397934482550864713725548411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_890463fbc1db0f96
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P03AtanH3 = N3.frac (15972420562821460829923935370656740610115617691911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5a8bff9a6d565a2b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10134004616951626289025 : Int) * (15972420562821460829923935370656740610115617691911 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-23123511961075111048750962946904427369175476846774811357360700098653825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH3) = N3.frac (-23123511961075111048750962946904427369175476846774811357360700098653825) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-23123511961075111048750962946904427369175476846774811357360700098653825 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19319700152756852070172517693437581537256445481397934482550864713725548411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH3)) = N3.frac (19319700152756852070172517693437581537256445481397934482550864713725548411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19319700152756852070172517693437581537256445481397934482550864713725548411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19319700152756852070172517693437581537256445481397934482550864713725548411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH3)) = q11EdgeS002G012082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P03AtanDown ^ 2) 2 3 q11EdgeS002G012082P03AtanH3 q11EdgeS002G012082P03AtanH2 q11EdgeS002G012082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f802b7d4058e324 : q11EdgeS002G012082P03AtanH1 = N3.frac (23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanH1_exact : hsum (-q11EdgeS002G012082P03AtanDown ^ 2) 1 5 = q11EdgeS002G012082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge8 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (-10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P03AtanH1 = N3.frac (23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f802b7d4058e324
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P03AtanH2 = N3.frac (19319700152756852070172517693437581537256445481397934482550864713725548411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_890463fbc1db0f96
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10134004616951626289025 : Int) * (19319700152756852070172517693437581537256445481397934482550864713725548411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-39157186109231795713240235796063457222116070559601843234452196104923237831506585558538583097855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH2) = N3.frac (-39157186109231795713240235796063457222116070559601843234452196104923237831506585558538583097855) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-39157186109231795713240235796063457222116070559601843234452196104923237831506585558538583097855 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH2)) = N3.frac (23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH2)) = q11EdgeS002G012082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P03AtanDown ^ 2) 1 4 q11EdgeS002G012082P03AtanH2 q11EdgeS002G012082P03AtanH1 q11EdgeS002G012082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff4f8d212bf45a55 : q11EdgeS002G012082P03AtanH0 = N3.frac (28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanH0_exact : hsum (-q11EdgeS002G012082P03AtanDown ^ 2) 0 6 = q11EdgeS002G012082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge8 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (-10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082P03AtanH0 = N3.frac (28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff4f8d212bf45a55
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082P03AtanH1 = N3.frac (23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8f802b7d4058e324
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10134004616951626289025 : Int) * (23378385836802315519205518060476882888963401534244374939714101097729647270092526293576967207008771 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-78972223335677058236129321155870937208746919396172580214057129408681250225755201096856909830750466620968937239118679425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH1) = N3.frac (-78972223335677058236129321155870937208746919396172580214057129408681250225755201096856909830750466620968937239118679425) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-78972223335677058236129321155870937208746919396172580214057129408681250225755201096856909830750466620968937239118679425 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH1)) = N3.frac (28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082P03AtanDown ^ 2)) * q11EdgeS002G012082P03AtanH1)) = q11EdgeS002G012082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082P03AtanDown ^ 2) 0 5 q11EdgeS002G012082P03AtanH1 q11EdgeS002G012082P03AtanH0 q11EdgeS002G012082P03AtanH1_exact hBridge33
theorem q11EdgeS002G012082P03AtanP0_exact : (q11EdgeS002G012082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_49c3cfd54479470f : q11EdgeS002G012082P03AtanP1 = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanP1_exact : (q11EdgeS002G012082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G012082P03AtanP1 = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49c3cfd54479470f
  have hBridge2 : q11EdgeS002G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge10 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10134004616951626289025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P03AtanP0 * (q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10134004616951626289025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10134004616951626289025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P03AtanP0 * (q11EdgeS002G012082P03AtanDown ^ 2)) = q11EdgeS002G012082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03AtanDown ^ 2) 0 q11EdgeS002G012082P03AtanP0 q11EdgeS002G012082P03AtanP1 q11EdgeS002G012082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2fd01645e63e9f4a : q11EdgeS002G012082P03AtanP2 = N3.frac (102698049576396877868278192872763492835450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanP2_exact : (q11EdgeS002G012082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G012082P03AtanP2 = N3.frac (102698049576396877868278192872763492835450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2fd01645e63e9f4a
  have hBridge2 : q11EdgeS002G012082P03AtanP1 = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_49c3cfd54479470f
  have hBridge3 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge10 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10134004616951626289025 : Int) * (10134004616951626289025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (102698049576396877868278192872763492835450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P03AtanP1 * (q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (102698049576396877868278192872763492835450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102698049576396877868278192872763492835450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (102698049576396877868278192872763492835450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P03AtanP1 * (q11EdgeS002G012082P03AtanDown ^ 2)) = q11EdgeS002G012082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03AtanDown ^ 2) 1 q11EdgeS002G012082P03AtanP1 q11EdgeS002G012082P03AtanP2 q11EdgeS002G012082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4cb8da7b959222d1 : q11EdgeS002G012082P03AtanP3 = N3.frac (1040742508559132968773611480661109266520580688873582053232366890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanP3_exact : (q11EdgeS002G012082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G012082P03AtanP3 = N3.frac (1040742508559132968773611480661109266520580688873582053232366890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4cb8da7b959222d1
  have hBridge2 : q11EdgeS002G012082P03AtanP2 = N3.frac (102698049576396877868278192872763492835450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2fd01645e63e9f4a
  have hBridge3 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge10 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102698049576396877868278192872763492835450625 : Int) * (10134004616951626289025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1040742508559132968773611480661109266520580688873582053232366890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P03AtanP2 * (q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (1040742508559132968773611480661109266520580688873582053232366890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1040742508559132968773611480661109266520580688873582053232366890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1040742508559132968773611480661109266520580688873582053232366890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P03AtanP2 * (q11EdgeS002G012082P03AtanDown ^ 2)) = q11EdgeS002G012082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03AtanDown ^ 2) 2 q11EdgeS002G012082P03AtanP2 q11EdgeS002G012082P03AtanP3 q11EdgeS002G012082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0101a37bc8e8015d : q11EdgeS002G012082P03AtanP4 = N3.frac (10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanP4_exact : (q11EdgeS002G012082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G012082P03AtanP4 = N3.frac (10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0101a37bc8e8015d
  have hBridge2 : q11EdgeS002G012082P03AtanP3 = N3.frac (1040742508559132968773611480661109266520580688873582053232366890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4cb8da7b959222d1
  have hBridge3 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge10 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1040742508559132968773611480661109266520580688873582053232366890625 : Int) * (10134004616951626289025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P03AtanP3 * (q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P03AtanP3 * (q11EdgeS002G012082P03AtanDown ^ 2)) = q11EdgeS002G012082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03AtanDown ^ 2) 3 q11EdgeS002G012082P03AtanP3 q11EdgeS002G012082P03AtanP4 q11EdgeS002G012082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bab9698e331e7e91 : q11EdgeS002G012082P03AtanP5 = N3.frac (106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanP5_exact : (q11EdgeS002G012082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G012082P03AtanP5 = N3.frac (106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bab9698e331e7e91
  have hBridge2 : q11EdgeS002G012082P03AtanP4 = N3.frac (10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0101a37bc8e8015d
  have hBridge3 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge10 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10546889386796070945760259610855839137288605924984360242652408786875674435142746812890625 : Int) * (10134004616951626289025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P03AtanP4 * (q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P03AtanP4 * (q11EdgeS002G012082P03AtanDown ^ 2)) = q11EdgeS002G012082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03AtanDown ^ 2) 4 q11EdgeS002G012082P03AtanP4 q11EdgeS002G012082P03AtanP5 q11EdgeS002G012082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_da1d578af4996ee9 : q11EdgeS002G012082P03AtanP6 = N3.frac (1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanP6_exact : (q11EdgeS002G012082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G012082P03AtanP6 = N3.frac (1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da1d578af4996ee9
  have hBridge2 : q11EdgeS002G012082P03AtanP5 = N3.frac (106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bab9698e331e7e91
  have hBridge3 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100667793345 : Int) * (100667793345 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10134004616951626289025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082P03AtanDown ^ 2) = (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanDown) := pow_two q11EdgeS002G012082P03AtanDown
  have hBridge10 : (q11EdgeS002G012082P03AtanDown ^ 2) = N3.frac (10134004616951626289025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106882225740269489622911859354335895438635522970466769983654884998596105240681589007511837248821251501962890625 : Int) * (10134004616951626289025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082P03AtanP5 * (q11EdgeS002G012082P03AtanDown ^ 2)) = N3.frac (1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082P03AtanP5 * (q11EdgeS002G012082P03AtanDown ^ 2)) = q11EdgeS002G012082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082P03AtanDown ^ 2) 5 q11EdgeS002G012082P03AtanP5 q11EdgeS002G012082P03AtanP6 q11EdgeS002G012082P03AtanP5_exact hBridge19
def q11EdgeS002G012082P03AtanSeries : QI := ⟨((44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Rat) / (143 * 2 ^ 520)), ((44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS002G012082P03AtanShifted : QI := ⟨((44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Rat) / (143 * 2 ^ 520)), ((44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS002G012082P03AtanPositive : QI := ⟨((69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989 : Rat) / (13637542724609375 * 2 ^ 520)), ((69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS002G012082P03AtanValue : QI := ⟨((203340114273 : Rat) / 137438953472), ((813360457093 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4dd088a7a5e6fcf3 : q11EdgeS002G012082P03AtanSeries.lo = N3.frac (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cf67cf60ba8e972 : q11EdgeS002G012082P03AtanSeries.hi = N3.frac (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanSeries_exact : atser q11EdgeS002G012082P03AtanRatio = q11EdgeS002G012082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082P03AtanRatio q11EdgeS002G012082P03AtanDown q11EdgeS002G012082P03AtanUp q11EdgeS002G012082P03AtanH0 q11EdgeS002G012082P03AtanP6 q11EdgeS002G012082P03AtanSeries
    q11EdgeS002G012082P03AtanDown_exact q11EdgeS002G012082P03AtanUp_exact q11EdgeS002G012082P03AtanH0_exact q11EdgeS002G012082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P03AtanDown = N3.frac (100667793345) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082P03AtanUp = N3.frac (50333896673) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082P03AtanH0 = N3.frac (28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff4f8d212bf45a55
  have hBridge7 : q11EdgeS002G012082P03AtanP6 = N3.frac (1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_da1d578af4996ee9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100667793345 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100667793345 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G012082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (100667793345 : Int) * (28325776435620317427978981570877259680418016801725286060923195792538442591959497939829241976250765679173965954461103747711 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (2851493408557696811723090037780635447868221658610818936642025353960233431815524897216683375853211477289103375007756072915175964783295 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanH0) = N3.frac (2851493408557696811723090037780635447868221658610818936642025353960233431815524897216683375853211477289103375007756072915175964783295) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100667793345 : Int) * (1083144969121956960766497869971265103321655135243903426022894286118345842146216167953347992363054025809644399776822278108730712890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (109037813914245569428426080373649996509394452218091296262010217233742941450415280469225447296074560883275578744669709213441820845527965087890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanP6) = N3.frac (109037813914245569428426080373649996509394452218091296262010217233742941450415280469225447296074560883275578744669709213441820845527965087890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (109037813914245569428426080373649996509394452218091296262010217233742941450415280469225447296074560883275578744669709213441820845527965087890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (109037813914245569428426080373649996509394452218091296262010217233742941450415280469225447296074560883275578744669709213441820845527965087890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanP6) / (13 : Rat)) = N3.frac (109037813914245569428426080373649996509394452218091296262010217233742941450415280469225447296074560883275578744669709213441820845527965087890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((2851493408557696811723090037780635447868221658610818936642025353960233431815524897216683375853211477289103375007756072915175964783295 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (109037813914245569428426080373649996509394452218091296262010217233742941450415280469225447296074560883275578744669709213441820845527965087890625 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanH0) - ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanP6) / (13 : Rat))) = N3.frac (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((2851493408557696811723090037780635447868221658610818936642025353960233431815524897216683375853211477289103375007756072915175964783295 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (109037813914245569428426080373649996509394452218091296262010217233742941450415280469225447296074560883275578744669709213441820845527965087890625 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (44814172078863440890176320344189430006626264552682559286993774015654704002362316777257743080786838554207370083540124226762437943917830572148806768032762485835 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanH0) + ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanP6) / (13 : Rat))) = N3.frac (44814172078863440890176320344189430006626264552682559286993774015654704002362316777257743080786838554207370083540124226762437943917830572148806768032762485835) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50333896673 : Int) * 1099511627776 - (100667793345 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G012082P03AtanUp - q11EdgeS002G012082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((44814172078863440890176320344189430006626264552682559286993774015654704002362316777257743080786838554207370083540124226762437943917830572148806768032762485835 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanH0) + ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P03AtanUp - q11EdgeS002G012082P03AtanDown)) = N3.frac (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G012082P03AtanSeries.lo = N3.frac (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dd088a7a5e6fcf3
  have hBridge52 : q11EdgeS002G012082P03AtanSeries.hi = N3.frac (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cf67cf60ba8e972
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanH0) - ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanP6) / (13 : Rat))) = q11EdgeS002G012082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanH0) + ((q11EdgeS002G012082P03AtanDown * q11EdgeS002G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G012082P03AtanUp - q11EdgeS002G012082P03AtanDown)) = q11EdgeS002G012082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_29369f59fb95078a : q11EdgeS002G012082P03AtanShifted.lo = N3.frac (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b2a148f349a120ef : q11EdgeS002G012082P03AtanShifted.hi = N3.frac (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanShifted_exact : atanS q11EdgeS002G012082P03AtanReduced = q11EdgeS002G012082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082P03AtanReduced q11EdgeS002G012082P03AtanRatio q11EdgeS002G012082P03AtanIndex q11EdgeS002G012082P03AtanSeries q11EdgeS002G012082P03AtanShifted
    q11EdgeS002G012082P03AtanIndex_exact q11EdgeS002G012082P03AtanRatio_exact q11EdgeS002G012082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P03AtanSeries.lo = N3.frac (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dd088a7a5e6fcf3
  have hBridge5 : q11EdgeS002G012082P03AtanSeries.hi = N3.frac (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cf67cf60ba8e972
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G012082P03AtanSeries.lo) = N3.frac (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G012082P03AtanSeries.hi) = N3.frac (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G012082P03AtanShifted.lo = N3.frac (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29369f59fb95078a
  have hBridge17 : q11EdgeS002G012082P03AtanShifted.hi = N3.frac (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2a148f349a120ef
  have hInt18 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G012082P03AtanSeries.lo) = q11EdgeS002G012082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G012082P03AtanSeries.hi) = q11EdgeS002G012082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G012082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_39f464f16e990586 : q11EdgeS002G012082P03AtanPositive.lo = N3.frac (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55f147aabfa8d7eb : q11EdgeS002G012082P03AtanPositive.hi = N3.frac (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082P03AtanPositive_exact : atanP q11EdgeS002G012082P03AtanMagnitude = q11EdgeS002G012082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082P03AtanMagnitude q11EdgeS002G012082P03AtanReduced q11EdgeS002G012082P03AtanShifted q11EdgeS002G012082P03AtanPositive
    q11EdgeS002G012082P03AtanReduced_exact q11EdgeS002G012082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P03AtanMagnitude = N3.frac (555464050252944229719) (50856524668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (50856524668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50856524668749999999 rfl
  have hInt7 : (1 : Int) * 50856524668750000000 < (555464050252944229719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 504607525584194229718 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082P03AtanShifted.lo = N3.frac (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29369f59fb95078a
  have hBridge24 : q11EdgeS002G012082P03AtanShifted.hi = N3.frac (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2a148f349a120ef
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (44814172079309850932871507233276998410486687334404608821394864890227563447588744935908969564464042326945449435415979477912799090991879632670944992831561981003 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989 : Int) * 100000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P03AtanShifted.hi) = N3.frac (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (44814172078861042058270206941662004632858044252759352609044976007136939777583174432545833944616515594366856443200692164030055210315134852090205152800828892085 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123 : Int) * 200000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P03AtanShifted.lo) = N3.frac (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082P03AtanPositive.lo = N3.frac (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39f464f16e990586
  have hBridge46 : q11EdgeS002G012082P03AtanPositive.hi = N3.frac (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55f147aabfa8d7eb
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082P03AtanShifted.hi) = q11EdgeS002G012082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082P03AtanShifted.lo) = q11EdgeS002G012082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082P03AtanValue_exact : atanI q11EdgeS002G012082P03AtanArgument = q11EdgeS002G012082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082P03AtanArgument q11EdgeS002G012082P03AtanMagnitude q11EdgeS002G012082P03AtanPositive q11EdgeS002G012082P03AtanValue
    q11EdgeS002G012082P03AtanMagnitude_exact q11EdgeS002G012082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P03AtanArgument = N3.frac (555464050252944229719) (50856524668750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (50856524668750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50856524668749999999 rfl
  have hInt7 : (0 : Int) * 50856524668750000000 ≤ (555464050252944229719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555464050252944229719 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082P03AtanPositive.lo = N3.frac (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39f464f16e990586
  have hBridge10 : q11EdgeS002G012082P03AtanPositive.hi = N3.frac (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_55f147aabfa8d7eb
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1626720914184 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39605444697034142180160802442365251192858201537827522861418910893510693512855605612059142323049579216241103548521028201418291623948943012120582749172217269843059503964094464 rfl
  have hInt13 : (69254355693284091418002546625544116920722193313077105096755863362057694802866533838316263619482675419682433059577098582343592987253279408180795329054738427021705818760749989 : Int) * 1099511627776 < ((1626720914184 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7204040995880686561027810222269416683839779720588303628192155670264019775731240522771619997210850231016576034503080814013515144657218108542015195355859530156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS002G012082P03AtanPositive.lo) = N3.frac (1626720914184) 1099511627776 := root129_rdn_cert (1626720914184 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1626720914186 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39856980710850487944891394411566590753724000418858080086240856283075308591116198663361505299071349554639692038663600016673713560613280559838856691383504338188546876477800447 rfl
  have hInt17 : (69254355693326893167904839397371021861397420727906059248626944905302233620640742974327574893812069643011253103498736815269687739755644442983137834580387668381511423229484123 : Int) * 1099511627776 ≤ (1626720914186 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6952504982064340796297218253068077122973980839557746403370210280699404697470647471469257021189079892617987544360508998758093207992880560823741253144572461811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS002G012082P03AtanPositive.hi) = N3.frac (1626720914186) 1099511627776 := root129_rup_cert (1626720914186 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082P03AtanValue.lo = N3.frac (203340114273) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G012082P03AtanValue.hi = N3.frac (813360457093) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626720914184 : Int) * 137438953472 = (203340114273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082P03AtanPositive.lo) = q11EdgeS002G012082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626720914186 : Int) * 549755813888 = (813360457093 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082P03AtanPositive.hi) = q11EdgeS002G012082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082P03 : EV := ⟨⟨((-564319703453 : Rat) / 1099511627776), ((-282159851723 : Rat) / 549755813888)⟩, ⟨((1262977403235 : Rat) / 2199023255552), ((1262977403241 : Rat) / 2199023255552)⟩, ⟨((203340114273 : Rat) / 137438953472), ((813360457093 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G012082P03AtU_exact : edge q11EdgeS002G012082P03U q11EdgeS002G012082Y = q11EdgeS002G012082P03 := by
  refine q11Edge082_exact q11EdgeS002G012082P03U q11EdgeS002G012082Y q11EdgeS002G012082P03LogArgument q11EdgeS002G012082P03AtanArgument q11EdgeS002G012082P03LogValue q11EdgeS002G012082P03AtanValue q11EdgeS002G012082P03
    q11EdgeS002G012082P03LogArgument_exact q11EdgeS002G012082P03AtanArgument_exact q11EdgeS002G012082P03LogValue_exact q11EdgeS002G012082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082P03U = N3.frac (555464050252944229719) (314078237547801561250) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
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
  have hInt17 : 0 < (314078237547801561250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314078237547801561249 rfl
  have hInt18 : (0 : Int) * 314078237547801561250 ≤ (555464050252944229719 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 555464050252944229719 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082P03LogValue.lo = N3.frac (1262977403235) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G012082P03LogValue.hi = N3.frac (1262977403241) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1262977403235 : Int) * (2199023255552 : Int) = (1262977403235 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.lo) = N3.frac (1262977403235) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1262977403241 : Int) * (2199023255552 : Int) = (1262977403241 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.hi) = N3.frac (1262977403241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082P03AtanValue.lo = N3.frac (203340114273) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G012082P03AtanValue.hi = N3.frac (813360457093) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1262977403235 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936045852317 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.lo) - (1 : Rat)) = N3.frac (-936045852317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314078237547801561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (555464050252944229719 : Int) * (-936045852317 : Int) * (690665348430400994440443330560000 : Int) = (-519939820350470100945988396408923 : Int) * 314078237547801561250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.lo) - (1 : Rat))) = N3.frac (-519939820350470100945988396408923) (690665348430400994440443330560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (539582303461250776906596352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (203340114273 : Int) * (539582303461250776906596352 : Int) = (129264644220890855900859375 : Int) * 251262590038241249 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082P03AtanValue.lo) = N3.frac (129264644220890855900859375) (539582303461250776906596352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (539582303461250776906596352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-519939820350470100945988396408923 : Int) * 539582303461250776906596352 + (129264644220890855900859375 : Int) * 690665348430400994440443330560000) * (690665348430400994440443330560000 : Int) = (-354481075747729805392888396408923 : Int) * 690665348430400994440443330560000 * 539582303461250776906596352 := rfl
  have hBridge57 : ((q11EdgeS002G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P03AtanValue.lo)) = N3.frac (-354481075747729805392888396408923) (690665348430400994440443330560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1262977403241 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936045852311 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.hi) - (1 : Rat)) = N3.frac (-936045852311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314078237547801561250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (555464050252944229719 : Int) * (-936045852311 : Int) * (690665348430400994440443330560000 : Int) = (-519939820347137316644470731030609 : Int) * 314078237547801561250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.hi) - (1 : Rat))) = N3.frac (-519939820347137316644470731030609) (690665348430400994440443330560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (813360457093 : Int) * (2158329213845003107626385408 : Int) = (517058576884199130161796875 : Int) * 251262590038241249 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082P03AtanValue.hi) = N3.frac (517058576884199130161796875) (2158329213845003107626385408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2158329213845003107626385408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690665348430400994440443330560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-519939820347137316644470731030609 : Int) * 2158329213845003107626385408 + (517058576884199130161796875 : Int) * 690665348430400994440443330560000) * (690665348430400994440443330560000 : Int) = (-354481075744193594992695731030609 : Int) * 690665348430400994440443330560000 * 2158329213845003107626385408 := rfl
  have hBridge77 : ((q11EdgeS002G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P03AtanValue.hi)) = N3.frac (-354481075744193594992695731030609) (690665348430400994440443330560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690665348430400994440443330560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-564319703453 : Int) * 690665348430400994440443330560000 ≤ (-354481075747729805392888396408923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332853528340858021593571762634752 rfl
  have hInt80 : (-354481075747729805392888396408923 : Int) * 1099511627776 < ((-564319703453 : Int)+1) * 690665348430400994440443330560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357811820089542972846871567925247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P03AtanValue.lo))) = N3.frac (-564319703453) 1099511627776 := root129_rdn_cert (-564319703453 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690665348430400994440443330560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-564319703446 : Int)-1) * 690665348430400994440443330560000 < (-354481075744193594992695731030609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76965891032709949077016769724415 rfl
  have hInt84 : (-354481075744193594992695731030609 : Int) * 1099511627776 ≤ (-564319703446 : Int) * 690665348430400994440443330560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 613699457397691045363426560835584 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P03AtanValue.hi))) = N3.frac (-564319703446) 1099511627776 := root129_rup_cert (-564319703446 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082P03.g.lo = N3.frac (-564319703453) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-564319703453 : Int) * 1099511627776 = (-564319703453 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P03AtanValue.lo))) = q11EdgeS002G012082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082P03.g.hi = N3.frac (-282159851723) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-564319703446 : Int) * 549755813888 = (-282159851723 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082P03AtanValue.hi))) = q11EdgeS002G012082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082P03.l.lo = N3.frac (1262977403235) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1262977403235 : Int) * 2199023255552 = (1262977403235 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.lo) = q11EdgeS002G012082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082P03.l.hi = N3.frac (1262977403241) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1262977403241 : Int) * 2199023255552 = (1262977403241 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082P03LogValue.hi) = q11EdgeS002G012082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082P03.a.lo = N3.frac (203340114273) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (203340114273 : Int) * 137438953472 = (203340114273 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G012082P03AtanValue.lo = q11EdgeS002G012082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082P03.a.hi = N3.frac (813360457093) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (813360457093 : Int) * 549755813888 = (813360457093 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G012082P03AtanValue.hi = q11EdgeS002G012082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082P03_exact : edge (q11EdgeS002G012082X - pinnedEdge 3) q11EdgeS002G012082Y = q11EdgeS002G012082P03 := by
  rw [q11EdgeS002G012082P03U_exact]
  exact q11EdgeS002G012082P03AtU_exact

end Li2Lean.P0.Q11Data
end
