/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G038.Coordinates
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
def q11EdgeS000G038082E0U : Rat := ((751959048126466313209 : Rat) / 312772648958280205000)
def q11EdgeS000G038082E0LogArgument : Rat := ((565889222059922913185568908440676887877681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082E0AtanArgument : Rat := ((751959048126466313209 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082E0U_exact : q11EdgeS000G038082X = q11EdgeS000G038082E0U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082E0U = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751959048126466313209 : Int) * 312772648958280205000 = (751959048126466313209 : Int) * 312772648958280205000 := rfl
  have hBridge6 : q11EdgeS000G038082X = q11EdgeS000G038082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G038082E0LogArgument_exact : q11EdgeS000G038082E0U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082E0LogArgument := by
  have hBridge1 : q11EdgeS000G038082E0U = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751959048126466313209 : Int) * (751959048126466313209 : Int) * (97826729936379579405966631294842025000000 : Int) = (565442410059261280985412658440676887877681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082E0U * q11EdgeS000G038082E0U) = N3.frac (565442410059261280985412658440676887877681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0U ^ 2) = (q11EdgeS000G038082E0U * q11EdgeS000G038082E0U) := pow_two q11EdgeS000G038082E0U
  have hBridge8 : (q11EdgeS000G038082E0U ^ 2) = N3.frac (565442410059261280985412658440676887877681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((565442410059261280985412658440676887877681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (565889222059922913185568908440676887877681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082E0U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (565889222059922913185568908440676887877681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082E0LogArgument = N3.frac (565889222059922913185568908440676887877681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (565889222059922913185568908440676887877681 : Int) * 97826729936379579405966631294842025000000 = (565889222059922913185568908440676887877681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082E0U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082E0AtanArgument_exact : q11EdgeS000G038082E0U / q11EdgeS000G038082Y = q11EdgeS000G038082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G038082E0U = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751959048126466313209 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (751959048126466313209 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082E0U / q11EdgeS000G038082Y) = N3.frac (751959048126466313209) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082E0AtanArgument = N3.frac (751959048126466313209) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751959048126466313209 : Int) * 21137928012500000000 = (751959048126466313209 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082E0U / q11EdgeS000G038082Y) = q11EdgeS000G038082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082E0LogK : Int := 3
def q11EdgeS000G038082E0LogDown : Rat := ((99378797737 : Rat) / 137438953472)
def q11EdgeS000G038082E0LogUp : Rat := ((795030381897 : Rat) / 1099511627776)
def q11EdgeS000G038082E0LogY : Rat := ((-38060155735 : Rat) / 236817751209)
theorem q11EdgeS000G038082E0LogK_exact : logRed q11EdgeS000G038082E0LogArgument = q11EdgeS000G038082E0LogK := by
  have hBridge1 : q11EdgeS000G038082E0LogArgument = N3.frac (565889222059922913185568908440676887877681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (45185238691182341717268834640612322432721 : Int) * 565889222059922913185568908440676887877681 + (-261378864326489682653466916161978046379864 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082E0LogArgument.num = (565889222059922913185568908440676887877681 : Int) ∧ q11EdgeS000G038082E0LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (45185238691182341717268834640612322432721) (-261378864326489682653466916161978046379864) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 565889222059922913185568908440676887877681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (565889222059922913185568908440676887877681 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 565889222059922913185568908440676887877681 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391306919745518317623866525179368100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (565889222059922913185568908440676887877681 : Int) * 1 * (391306919745518317623866525179368100000000 : Int) = (565889222059922913185568908440676887877681 : Int) * 97826729936379579405966631294842025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082E0LogArgument / pow2z (2 : Int)) = N3.frac (565889222059922913185568908440676887877681) (391306919745518317623866525179368100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (391306919745518317623866525179368100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391306919745518317623866525179368099999999 rfl
  have hInt41 : (4 : Int) * 391306919745518317623866525179368100000000 < (565889222059922913185568908440676887877681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132439987197695469061240624604558263633042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G038082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G038082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 565889222059922913185568908440676887877681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G038082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G038082E0LogDown_exact : rdn (q11EdgeS000G038082E0LogArgument / pow2z q11EdgeS000G038082E0LogK) = q11EdgeS000G038082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G038082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogArgument = N3.frac (565889222059922913185568908440676887877681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782613839491036635247733050358736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565889222059922913185568908440676887877681 : Int) * 1 * (782613839491036635247733050358736200000000 : Int) = (565889222059922913185568908440676887877681 : Int) * 97826729936379579405966631294842025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E0LogArgument / pow2z q11EdgeS000G038082E0LogK) = N3.frac (565889222059922913185568908440676887877681) (782613839491036635247733050358736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782613839491036635247733050358736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795030381896 : Int) * 782613839491036635247733050358736200000000 ≤ (565889222059922913185568908440676887877681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346467699812742477257110035731043090067456 rfl
  have hInt18 : (565889222059922913185568908440676887877681 : Int) * 1099511627776 < ((795030381896 : Int)+1) * 782613839491036635247733050358736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436146139678294157990623014627693109932543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082E0LogArgument / pow2z q11EdgeS000G038082E0LogK)) = N3.frac (795030381896) 1099511627776 := root129_rdn_cert (795030381896 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082E0LogDown = N3.frac (99378797737) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795030381896 : Int) * 137438953472 = (99378797737 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082E0LogArgument / pow2z q11EdgeS000G038082E0LogK)) = q11EdgeS000G038082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082E0LogUp_exact : rup (q11EdgeS000G038082E0LogArgument / pow2z q11EdgeS000G038082E0LogK) = q11EdgeS000G038082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G038082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G038082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogArgument = N3.frac (565889222059922913185568908440676887877681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782613839491036635247733050358736200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (565889222059922913185568908440676887877681 : Int) * 1 * (782613839491036635247733050358736200000000 : Int) = (565889222059922913185568908440676887877681 : Int) * 97826729936379579405966631294842025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E0LogArgument / pow2z q11EdgeS000G038082E0LogK) = N3.frac (565889222059922913185568908440676887877681) (782613839491036635247733050358736200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782613839491036635247733050358736200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795030381897 : Int)-1) * 782613839491036635247733050358736200000000 < (565889222059922913185568908440676887877681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346467699812742477257110035731043090067455 rfl
  have hInt18 : (565889222059922913185568908440676887877681 : Int) * 1099511627776 ≤ (795030381897 : Int) * 782613839491036635247733050358736200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436146139678294157990623014627693109932544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082E0LogArgument / pow2z q11EdgeS000G038082E0LogK)) = N3.frac (795030381897) 1099511627776 := root129_rup_cert (795030381897 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082E0LogUp = N3.frac (795030381897) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795030381897 : Int) * 1099511627776 = (795030381897 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082E0LogArgument / pow2z q11EdgeS000G038082E0LogK)) = q11EdgeS000G038082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082E0LogY_exact : logCoordinate q11EdgeS000G038082E0LogDown = q11EdgeS000G038082E0LogY := by
  have hBridge1 : q11EdgeS000G038082E0LogDown = N3.frac (99378797737) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((99378797737 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-38060155735 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082E0LogDown - (1 : Rat)) = N3.frac (-38060155735) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((99378797737 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (236817751209 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082E0LogDown + (1 : Rat)) = N3.frac (236817751209) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-38060155735 : Int) * 137438953472 * (236817751209 : Int) = (-38060155735 : Int) * 137438953472 * (236817751209 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082E0LogDown - (1 : Rat)) / (q11EdgeS000G038082E0LogDown + (1 : Rat))) = N3.frac (-38060155735) (236817751209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082E0LogDown = ((q11EdgeS000G038082E0LogDown - (1 : Rat)) / (q11EdgeS000G038082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082E0LogDown = N3.frac (-38060155735) (236817751209) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt23 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-38060155735 : Int) * 236817751209 = (-38060155735 : Int) * 236817751209 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082E0LogDown = q11EdgeS000G038082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082E0LogH0 : Rat := ((228009608708254085461960244849917510474180264697848813095298841808264384595985705693241979242885280838298393328268 : Rat) / 226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793)
def q11EdgeS000G038082E0LogH1 : Rat := ((1364662794105139924413796152898800235597188207305566650876149932012217652472633101547777211 : Rat) / 4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753)
def q11EdgeS000G038082E0LogH2 : Rat := ((73217567781107867510522333834116860544632676993997131203016895608288 : Rat) / 359322524373907700300235018214261042731403389415056844415632003634565)
def q11EdgeS000G038082E0LogH3 : Rat := ((1307690298684480322430749023034825914336117173 : Rat) / 8969825043082601992170213741661299138022837911)
def q11EdgeS000G038082E0LogH4 : Rat := ((7777114805626149519636 : Rat) / 68545457796062892286499)
def q11EdgeS000G038082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082E0LogP1 : Rat := ((1448575454572453390225 : Rat) / 56082647287687820961681)
def q11EdgeS000G038082E0LogP2 : Rat := ((2098370847589789975605739958280096125550625 : Rat) / 3145263326795198101150594428894221775670345761)
def q11EdgeS000G038082E0LogP3 : Rat := ((3039648504408964325329815726702757191320328696569092526117640625 : Rat) / 176394693783554689238297190759728148249961663894664269076764801784241)
def q11EdgeS000G038082E0LogP4 : Rat := ((4403160214014693590675704003960919275494125416088122554701200468295971482959437890625 : Rat) / 9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121)
def q11EdgeS000G038082E0LogP5 : Rat := ((6378309808571675923000495998254191643362288866606953890194915816500839717252407510126962755398603994140625 : Rat) / 554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401)
def q11EdgeS000G038082E0LogP6 : Rat := ((9239463030355653615523539179927888855743691368983920050651089874381816530014517534275645772258054581288707476896776816650390625 : Rat) / 31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081)
theorem q11EdgeS000G038082E0LogH6_exact : hsum (q11EdgeS000G038082E0LogY ^ 2) 6 0 = q11EdgeS000G038082E0LogH6 := by
  have hBridge1 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt2 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge6 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge8 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082E0LogH5_exact : hsum (q11EdgeS000G038082E0LogY ^ 2) 5 1 = q11EdgeS000G038082E0LogH5 := by
  have hBridge1 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt2 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge6 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge8 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1448575454572453390225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 56082647287687820961681 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH6)) = q11EdgeS000G038082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 5 0 q11EdgeS000G038082E0LogH6 q11EdgeS000G038082E0LogH5 q11EdgeS000G038082E0LogH6_exact hBridge32
theorem q11EdgeS000G038082E0LogH4_exact : hsum (q11EdgeS000G038082E0LogY ^ 2) 4 2 = q11EdgeS000G038082E0LogH4 := by
  have hBridge1 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt2 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge6 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge8 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogH4 = N3.frac (7777114805626149519636) (68545457796062892286499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (616909120164566030578491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1448575454572453390225 : Int) * (1 : Int) * (616909120164566030578491 : Int) = (1448575454572453390225 : Int) * 56082647287687820961681 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH5) = N3.frac (1448575454572453390225) (616909120164566030578491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (616909120164566030578491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68545457796062892286499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 616909120164566030578491 + (1448575454572453390225 : Int) * 9) * (68545457796062892286499 : Int) = (7777114805626149519636 : Int) * 9 * 616909120164566030578491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH5)) = N3.frac (7777114805626149519636) (68545457796062892286499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68545457796062892286499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68545457796062892286499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7777114805626149519636 : Int) * 68545457796062892286499 = (7777114805626149519636 : Int) * 68545457796062892286499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH5)) = q11EdgeS000G038082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 4 1 q11EdgeS000G038082E0LogH5 q11EdgeS000G038082E0LogH4 q11EdgeS000G038082E0LogH5_exact hBridge32
theorem q11EdgeS000G038082E0LogH3_exact : hsum (q11EdgeS000G038082E0LogY ^ 2) 3 3 = q11EdgeS000G038082E0LogH3 := by
  have hBridge1 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt2 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge6 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge8 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogH3 = N3.frac (1307690298684480322430749023034825914336117173) (8969825043082601992170213741661299138022837911) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E0LogH4 = N3.frac (7777114805626149519636) (68545457796062892286499) := rfl
  have hInt19 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68545457796062892286499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1281403577583228856024316248808757019717548273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1448575454572453390225 : Int) * (7777114805626149519636 : Int) * (1281403577583228856024316248808757019717548273 : Int) = (3755245871607352343776110603724127802652700 : Int) * 56082647287687820961681 * 68545457796062892286499 := rfl
  have hBridge23 : ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH4) = N3.frac (3755245871607352343776110603724127802652700) (1281403577583228856024316248808757019717548273) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1281403577583228856024316248808757019717548273 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8969825043082601992170213741661299138022837911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1281403577583228856024316248808757019717548273 + (3755245871607352343776110603724127802652700 : Int) * 7) * (8969825043082601992170213741661299138022837911 : Int) = (1307690298684480322430749023034825914336117173 : Int) * 7 * 1281403577583228856024316248808757019717548273 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH4)) = N3.frac (1307690298684480322430749023034825914336117173) (8969825043082601992170213741661299138022837911) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8969825043082601992170213741661299138022837911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8969825043082601992170213741661299138022837911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1307690298684480322430749023034825914336117173 : Int) * 8969825043082601992170213741661299138022837911 = (1307690298684480322430749023034825914336117173 : Int) * 8969825043082601992170213741661299138022837911 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH4)) = q11EdgeS000G038082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 3 2 q11EdgeS000G038082E0LogH4 q11EdgeS000G038082E0LogH3 q11EdgeS000G038082E0LogH4_exact hBridge32
theorem q11EdgeS000G038082E0LogH2_exact : hsum (q11EdgeS000G038082E0LogY ^ 2) 2 4 = q11EdgeS000G038082E0LogH2 := by
  have hBridge1 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt2 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge6 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge8 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogH2 = N3.frac (73217567781107867510522333834116860544632676993997131203016895608288) (359322524373907700300235018214261042731403389415056844415632003634565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E0LogH3 = N3.frac (1307690298684480322430749023034825914336117173) (8969825043082601992170213741661299138022837911) := rfl
  have hInt19 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8969825043082601992170213741661299138022837911 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71864504874781540060047003642852208546280677883011368883126400726913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1448575454572453390225 : Int) * (1307690298684480322430749023034825914336117173 : Int) * (71864504874781540060047003642852208546280677883011368883126400726913 : Int) = (270612581265265490095066038252930399670399822197152463978098976275 : Int) * 56082647287687820961681 * 8969825043082601992170213741661299138022837911 := rfl
  have hBridge23 : ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH3) = N3.frac (270612581265265490095066038252930399670399822197152463978098976275) (71864504874781540060047003642852208546280677883011368883126400726913) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71864504874781540060047003642852208546280677883011368883126400726913 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (359322524373907700300235018214261042731403389415056844415632003634565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71864504874781540060047003642852208546280677883011368883126400726913 + (270612581265265490095066038252930399670399822197152463978098976275 : Int) * 5) * (359322524373907700300235018214261042731403389415056844415632003634565 : Int) = (73217567781107867510522333834116860544632676993997131203016895608288 : Int) * 5 * 71864504874781540060047003642852208546280677883011368883126400726913 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH3)) = N3.frac (73217567781107867510522333834116860544632676993997131203016895608288) (359322524373907700300235018214261042731403389415056844415632003634565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (359322524373907700300235018214261042731403389415056844415632003634565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359322524373907700300235018214261042731403389415056844415632003634565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73217567781107867510522333834116860544632676993997131203016895608288 : Int) * 359322524373907700300235018214261042731403389415056844415632003634565 = (73217567781107867510522333834116860544632676993997131203016895608288 : Int) * 359322524373907700300235018214261042731403389415056844415632003634565 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH3)) = q11EdgeS000G038082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 2 3 q11EdgeS000G038082E0LogH3 q11EdgeS000G038082E0LogH2 q11EdgeS000G038082E0LogH3_exact hBridge32
theorem q11EdgeS000G038082E0LogH1_exact : hsum (q11EdgeS000G038082E0LogY ^ 2) 1 5 = q11EdgeS000G038082E0LogH1 := by
  have hBridge1 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt2 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge6 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge8 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogH1 = N3.frac (1364662794105139924413796152898800235597188207305566650876149932012217652472633101547777211) (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E0LogH2 = N3.frac (73217567781107867510522333834116860544632676993997131203016895608288) (359322524373907700300235018214261042731403389415056844415632003634565) := rfl
  have hInt19 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359322524373907700300235018214261042731403389415056844415632003634565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1448575454572453390225 : Int) * (73217567781107867510522333834116860544632676993997131203016895608288 : Int) * (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 : Int) = (21212234306241549340470133794742806563283077385484653095927757091307510080334275841636960 : Int) * 56082647287687820961681 * 359322524373907700300235018214261042731403389415056844415632003634565 := rfl
  have hBridge23 : ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH2) = N3.frac (21212234306241549340470133794742806563283077385484653095927757091307510080334275841636960) (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 + (21212234306241549340470133794742806563283077385484653095927757091307510080334275841636960 : Int) * 3) * (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 : Int) = (1364662794105139924413796152898800235597188207305566650876149932012217652472633101547777211 : Int) * 3 * 4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH2)) = N3.frac (1364662794105139924413796152898800235597188207305566650876149932012217652472633101547777211) (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1364662794105139924413796152898800235597188207305566650876149932012217652472633101547777211 : Int) * 4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 = (1364662794105139924413796152898800235597188207305566650876149932012217652472633101547777211 : Int) * 4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH2)) = q11EdgeS000G038082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 1 4 q11EdgeS000G038082E0LogH2 q11EdgeS000G038082E0LogH1 q11EdgeS000G038082E0LogH2_exact hBridge32
theorem q11EdgeS000G038082E0LogH0_exact : hsum (q11EdgeS000G038082E0LogY ^ 2) 0 6 = q11EdgeS000G038082E0LogH0 := by
  have hBridge1 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt2 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge6 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge8 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082E0LogH0 = N3.frac (228009608708254085461960244849917510474180264697848813095298841808264384595985705693241979242885280838298393328268) (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082E0LogH1 = N3.frac (1364662794105139924413796152898800235597188207305566650876149932012217652472633101547777211) (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753) := rfl
  have hInt19 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1448575454572453390225 : Int) * (1364662794105139924413796152898800235597188207305566650876149932012217652472633101547777211 : Int) * (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 : Int) = (1976817027308967432740648940877510820824484524723746444769640127345418314653155968928549149128760553249945162475 : Int) * 56082647287687820961681 * 4030351679396695125219978057312172287101715389760245993340666524762730427176896477118420753 := rfl
  have hBridge23 : ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH1) = N3.frac (1976817027308967432740648940877510820824484524723746444769640127345418314653155968928549149128760553249945162475) (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 + (1976817027308967432740648940877510820824484524723746444769640127345418314653155968928549149128760553249945162475 : Int) * 1) * (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 : Int) = (228009608708254085461960244849917510474180264697848813095298841808264384595985705693241979242885280838298393328268 : Int) * 1 * 226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH1)) = N3.frac (228009608708254085461960244849917510474180264697848813095298841808264384595985705693241979242885280838298393328268) (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228009608708254085461960244849917510474180264697848813095298841808264384595985705693241979242885280838298393328268 : Int) * 226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 = (228009608708254085461960244849917510474180264697848813095298841808264384595985705693241979242885280838298393328268 : Int) * 226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082E0LogY ^ 2) * q11EdgeS000G038082E0LogH1)) = q11EdgeS000G038082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 0 5 q11EdgeS000G038082E0LogH1 q11EdgeS000G038082E0LogH0 q11EdgeS000G038082E0LogH1_exact hBridge32
theorem q11EdgeS000G038082E0LogP0_exact : (q11EdgeS000G038082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082E0LogP0 := by
  have hBridge1 : q11EdgeS000G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082E0LogP1_exact : (q11EdgeS000G038082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082E0LogP1 := by
  have hBridge1 : q11EdgeS000G038082E0LogP1 = N3.frac (1448575454572453390225) (56082647287687820961681) := rfl
  have hBridge2 : q11EdgeS000G038082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt4 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge8 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge10 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1448575454572453390225 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 1 * 56082647287687820961681 := rfl
  have hBridge15 : (q11EdgeS000G038082E0LogP0 * (q11EdgeS000G038082E0LogY ^ 2)) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1448575454572453390225 : Int) * 56082647287687820961681 = (1448575454572453390225 : Int) * 56082647287687820961681 := rfl
  have hBridge19 : (q11EdgeS000G038082E0LogP0 * (q11EdgeS000G038082E0LogY ^ 2)) = q11EdgeS000G038082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 0 q11EdgeS000G038082E0LogP0 q11EdgeS000G038082E0LogP1 q11EdgeS000G038082E0LogP0_exact hBridge19
theorem q11EdgeS000G038082E0LogP2_exact : (q11EdgeS000G038082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082E0LogP2 := by
  have hBridge1 : q11EdgeS000G038082E0LogP2 = N3.frac (2098370847589789975605739958280096125550625) (3145263326795198101150594428894221775670345761) := rfl
  have hBridge2 : q11EdgeS000G038082E0LogP1 = N3.frac (1448575454572453390225) (56082647287687820961681) := rfl
  have hBridge3 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt4 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge8 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge10 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge9.trans hBridge8
  have hInt11 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3145263326795198101150594428894221775670345761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1448575454572453390225 : Int) * (1448575454572453390225 : Int) * (3145263326795198101150594428894221775670345761 : Int) = (2098370847589789975605739958280096125550625 : Int) * 56082647287687820961681 * 56082647287687820961681 := rfl
  have hBridge15 : (q11EdgeS000G038082E0LogP1 * (q11EdgeS000G038082E0LogY ^ 2)) = N3.frac (2098370847589789975605739958280096125550625) (3145263326795198101150594428894221775670345761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3145263326795198101150594428894221775670345761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3145263326795198101150594428894221775670345761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2098370847589789975605739958280096125550625 : Int) * 3145263326795198101150594428894221775670345761 = (2098370847589789975605739958280096125550625 : Int) * 3145263326795198101150594428894221775670345761 := rfl
  have hBridge19 : (q11EdgeS000G038082E0LogP1 * (q11EdgeS000G038082E0LogY ^ 2)) = q11EdgeS000G038082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 1 q11EdgeS000G038082E0LogP1 q11EdgeS000G038082E0LogP2 q11EdgeS000G038082E0LogP1_exact hBridge19
theorem q11EdgeS000G038082E0LogP3_exact : (q11EdgeS000G038082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082E0LogP3 := by
  have hBridge1 : q11EdgeS000G038082E0LogP3 = N3.frac (3039648504408964325329815726702757191320328696569092526117640625) (176394693783554689238297190759728148249961663894664269076764801784241) := rfl
  have hBridge2 : q11EdgeS000G038082E0LogP2 = N3.frac (2098370847589789975605739958280096125550625) (3145263326795198101150594428894221775670345761) := rfl
  have hBridge3 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt4 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge8 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge10 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge9.trans hBridge8
  have hInt11 : (3145263326795198101150594428894221775670345761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (176394693783554689238297190759728148249961663894664269076764801784241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2098370847589789975605739958280096125550625 : Int) * (1448575454572453390225 : Int) * (176394693783554689238297190759728148249961663894664269076764801784241 : Int) = (3039648504408964325329815726702757191320328696569092526117640625 : Int) * 3145263326795198101150594428894221775670345761 * 56082647287687820961681 := rfl
  have hBridge15 : (q11EdgeS000G038082E0LogP2 * (q11EdgeS000G038082E0LogY ^ 2)) = N3.frac (3039648504408964325329815726702757191320328696569092526117640625) (176394693783554689238297190759728148249961663894664269076764801784241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (176394693783554689238297190759728148249961663894664269076764801784241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (176394693783554689238297190759728148249961663894664269076764801784241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3039648504408964325329815726702757191320328696569092526117640625 : Int) * 176394693783554689238297190759728148249961663894664269076764801784241 = (3039648504408964325329815726702757191320328696569092526117640625 : Int) * 176394693783554689238297190759728148249961663894664269076764801784241 := rfl
  have hBridge19 : (q11EdgeS000G038082E0LogP2 * (q11EdgeS000G038082E0LogY ^ 2)) = q11EdgeS000G038082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 2 q11EdgeS000G038082E0LogP2 q11EdgeS000G038082E0LogP3 q11EdgeS000G038082E0LogP2_exact hBridge19
theorem q11EdgeS000G038082E0LogP4_exact : (q11EdgeS000G038082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082E0LogP4 := by
  have hBridge1 : q11EdgeS000G038082E0LogP4 = N3.frac (4403160214014693590675704003960919275494125416088122554701200468295971482959437890625) (9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121) := rfl
  have hBridge2 : q11EdgeS000G038082E0LogP3 = N3.frac (3039648504408964325329815726702757191320328696569092526117640625) (176394693783554689238297190759728148249961663894664269076764801784241) := rfl
  have hBridge3 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt4 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge8 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge10 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge9.trans hBridge8
  have hInt11 : (176394693783554689238297190759728148249961663894664269076764801784241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3039648504408964325329815726702757191320328696569092526117640625 : Int) * (1448575454572453390225 : Int) * (9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121 : Int) = (4403160214014693590675704003960919275494125416088122554701200468295971482959437890625 : Int) * 176394693783554689238297190759728148249961663894664269076764801784241 * 56082647287687820961681 := rfl
  have hBridge15 : (q11EdgeS000G038082E0LogP3 * (q11EdgeS000G038082E0LogY ^ 2)) = N3.frac (4403160214014693590675704003960919275494125416088122554701200468295971482959437890625) (9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4403160214014693590675704003960919275494125416088122554701200468295971482959437890625 : Int) * 9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121 = (4403160214014693590675704003960919275494125416088122554701200468295971482959437890625 : Int) * 9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121 := rfl
  have hBridge19 : (q11EdgeS000G038082E0LogP3 * (q11EdgeS000G038082E0LogY ^ 2)) = q11EdgeS000G038082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 3 q11EdgeS000G038082E0LogP3 q11EdgeS000G038082E0LogP4 q11EdgeS000G038082E0LogP3_exact hBridge19
theorem q11EdgeS000G038082E0LogP5_exact : (q11EdgeS000G038082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082E0LogP5 := by
  have hBridge1 : q11EdgeS000G038082E0LogP5 = N3.frac (6378309808571675923000495998254191643362288866606953890194915816500839717252407510126962755398603994140625) (554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401) := rfl
  have hBridge2 : q11EdgeS000G038082E0LogP4 = N3.frac (4403160214014693590675704003960919275494125416088122554701200468295971482959437890625) (9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121) := rfl
  have hBridge3 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt4 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge8 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge10 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge9.trans hBridge8
  have hInt11 : (9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4403160214014693590675704003960919275494125416088122554701200468295971482959437890625 : Int) * (1448575454572453390225 : Int) * (554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401 : Int) = (6378309808571675923000495998254191643362288866606953890194915816500839717252407510126962755398603994140625 : Int) * 9892681394882797125539946140675331977431483229411512892745272378963065593979654989290669121 * 56082647287687820961681 := rfl
  have hBridge15 : (q11EdgeS000G038082E0LogP4 * (q11EdgeS000G038082E0LogY ^ 2)) = N3.frac (6378309808571675923000495998254191643362288866606953890194915816500839717252407510126962755398603994140625) (554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6378309808571675923000495998254191643362288866606953890194915816500839717252407510126962755398603994140625 : Int) * 554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401 = (6378309808571675923000495998254191643362288866606953890194915816500839717252407510126962755398603994140625 : Int) * 554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401 := rfl
  have hBridge19 : (q11EdgeS000G038082E0LogP4 * (q11EdgeS000G038082E0LogY ^ 2)) = q11EdgeS000G038082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 4 q11EdgeS000G038082E0LogP4 q11EdgeS000G038082E0LogP5 q11EdgeS000G038082E0LogP4_exact hBridge19
theorem q11EdgeS000G038082E0LogP6_exact : (q11EdgeS000G038082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082E0LogP6 := by
  have hBridge1 : q11EdgeS000G038082E0LogP6 = N3.frac (9239463030355653615523539179927888855743691368983920050651089874381816530014517534275645772258054581288707476896776816650390625) (31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081) := rfl
  have hBridge2 : q11EdgeS000G038082E0LogP5 = N3.frac (6378309808571675923000495998254191643362288866606953890194915816500839717252407510126962755398603994140625) (554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401) := rfl
  have hBridge3 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hInt4 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge8 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge10 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge9.trans hBridge8
  have hInt11 : (554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6378309808571675923000495998254191643362288866606953890194915816500839717252407510126962755398603994140625 : Int) * (1448575454572453390225 : Int) * (31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081 : Int) = (9239463030355653615523539179927888855743691368983920050651089874381816530014517534275645772258054581288707476896776816650390625 : Int) * 554807761398683471526266280867643635512782369515852436324026222307710189963270803868769328411947822517846190952401 * 56082647287687820961681 := rfl
  have hBridge15 : (q11EdgeS000G038082E0LogP5 * (q11EdgeS000G038082E0LogY ^ 2)) = N3.frac (9239463030355653615523539179927888855743691368983920050651089874381816530014517534275645772258054581288707476896776816650390625) (31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9239463030355653615523539179927888855743691368983920050651089874381816530014517534275645772258054581288707476896776816650390625 : Int) * 31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081 = (9239463030355653615523539179927888855743691368983920050651089874381816530014517534275645772258054581288707476896776816650390625 : Int) * 31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081 := rfl
  have hBridge19 : (q11EdgeS000G038082E0LogP5 * (q11EdgeS000G038082E0LogY ^ 2)) = q11EdgeS000G038082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0LogY ^ 2) 5 q11EdgeS000G038082E0LogP5 q11EdgeS000G038082E0LogP6 q11EdgeS000G038082E0LogP5_exact hBridge19
def q11EdgeS000G038082E0LogPositive : QI := ⟨((964931671873 : Rat) / 549755813888), ((482465835991 : Rat) / 274877906944)⟩
theorem q11EdgeS000G038082E0LogPositive_exact : logPos q11EdgeS000G038082E0LogArgument q11EdgeS000G038082E0LogK = q11EdgeS000G038082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082E0LogArgument q11EdgeS000G038082E0LogK q11EdgeS000G038082E0LogDown q11EdgeS000G038082E0LogUp q11EdgeS000G038082E0LogY q11EdgeS000G038082E0LogH0 q11EdgeS000G038082E0LogP6 q11EdgeS000G038082E0LogPositive
    q11EdgeS000G038082E0LogDown_exact q11EdgeS000G038082E0LogUp_exact q11EdgeS000G038082E0LogY_exact q11EdgeS000G038082E0LogH0_exact q11EdgeS000G038082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E0LogDown = N3.frac (99378797737) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G038082E0LogUp = N3.frac (795030381897) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082E0LogY = N3.frac (-38060155735) (236817751209) := rfl
  have hBridge7 : q11EdgeS000G038082E0LogH0 = N3.frac (228009608708254085461960244849917510474180264697848813095298841808264384595985705693241979242885280838298393328268) (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793) := rfl
  have hBridge8 : q11EdgeS000G038082E0LogP6 = N3.frac (9239463030355653615523539179927888855743691368983920050651089874381816530014517534275645772258054581288707476896776816650390625) (31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (99378797737 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99378797736 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (236817751209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236817751208 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-38060155735 : Int) * 1 < (0 : Int) * 236817751209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38060155734 rfl
  have hBridge16 : q11EdgeS000G038082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082E0LogY) = N3.frac (38060155735) (236817751209) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-38060155735) (236817751209))
  have hInt18 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-38060155735 : Int) * (228009608708254085461960244849917510474180264697848813095298841808264384595985705693241979242885280838298393328268 : Int) * (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 : Int) = (-8678081216512562672632206337366592150550794570863648545891981315587671487777151014518665867023851179444848202474165057816980 : Int) * 236817751209 * 226032791680945118029219595909039999653355780173125066650529201680918966281332549724313430093756520285048448165793 := rfl
  have hBridge22 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0) = N3.frac (-8678081216512562672632206337366592150550794570863648545891981315587671487777151014518665867023851179444848202474165057816980) (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8678081216512562672632206337366592150550794570863648545891981315587671487777151014518665867023851179444848202474165057816980 : Int) * (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 : Int) = (-17356162433025125345264412674733184301101589141727297091783962631175342975554302029037331734047702358889696404948330115633960 : Int) * 1 * 53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) = N3.frac (-17356162433025125345264412674733184301101589141727297091783962631175342975554302029037331734047702358889696404948330115633960) (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7368605167644638201145852252078953250420065927246031452198754661412992344937714815194752249439289793641487469380274036911970262066268392516916561929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38060155735 : Int) * (9239463030355653615523539179927888855743691368983920050651089874381816530014517534275645772258054581288707476896776816650390625 : Int) * (7368605167644638201145852252078953250420065927246031452198754661412992344937714815194752249439289793641487469380274036911970262066268392516916561929 : Int) = (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375 : Int) * 236817751209 * 31115087994994027327757624640973850395431426906004454154468444990549240297079434696198725398476384421706306657914574762631810217115946081 := rfl
  have hBridge32 : ((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) = N3.frac (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375) (7368605167644638201145852252078953250420065927246031452198754661412992344937714815194752249439289793641487469380274036911970262066268392516916561929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (236817751209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-38060155735 : Int) * (-38060155735 : Int) * (56082647287687820961681 : Int) = (1448575454572453390225 : Int) * 236817751209 * 236817751209 := rfl
  have hBridge37 : (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) = N3.frac (1448575454572453390225) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082E0LogY ^ 2) = (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogY) := pow_two q11EdgeS000G038082E0LogY
  have hBridge39 : (q11EdgeS000G038082E0LogY ^ 2) = N3.frac (1448575454572453390225) (56082647287687820961681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 56082647287687820961681 - (1448575454572453390225 : Int) * 1) * (56082647287687820961681 : Int) = (54634071833115367571456 : Int) * 1 * 56082647287687820961681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2)) = N3.frac (54634071833115367571456) (56082647287687820961681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (7368605167644638201145852252078953250420065927246031452198754661412992344937714815194752249439289793641487469380274036911970262066268392516916561929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (56082647287687820961681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (7178279262993038640936811466935394025771805671159132370193196142780775420260529487037324575483453903240418421817050838263869951992994325482023419904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54634071833115367571456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375 : Int) * 56082647287687820961681 * (7178279262993038640936811466935394025771805671159132370193196142780775420260529487037324575483453903240418421817050838263869951992994325482023419904 : Int) = (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375 : Int) * 7368605167644638201145852252078953250420065927246031452198754661412992344937714815194752249439289793641487469380274036911970262066268392516916561929 * (54634071833115367571456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))) = N3.frac (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375) (7178279262993038640936811466935394025771805671159132370193196142780775420260529487037324575483453903240418421817050838263869951992994325482023419904) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (7178279262993038640936811466935394025771805671159132370193196142780775420260529487037324575483453903240418421817050838263869951992994325482023419904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375 : Int) * (3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952 : Int) = (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375 : Int) * 1 * 7178279262993038640936811466935394025771805671159132370193196142780775420260529487037324575483453903240418421817050838263869951992994325482023419904 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2)))) = N3.frac (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375) (3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G038082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G038082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G038082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795030381897 : Int) * 137438953472 - (99378797737 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G038082E0LogUp - q11EdgeS000G038082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795030381896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (99378797737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (795030381896 : Int) = (1 : Int) * 1099511627776 * (99378797737 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082E0LogUp - q11EdgeS000G038082E0LogDown) / q11EdgeS000G038082E0LogDown) = N3.frac (1) (795030381896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17356162433025125345264412674733184301101589141727297091783962631175342975554302029037331734047702358889696404948330115633960 : Int) * 3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952 - (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375 : Int) * 53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737) * (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) = (-12801210642895236107149657334557920516422382706602979517413122017485832515127859609038159063181215264786879246412157797712853003545266918507967145885 : Int) * 53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 * 3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) = N3.frac (-12801210642895236107149657334557920516422382706602979517413122017485832515127859609038159063181215264786879246412157797712853003545266918507967145885) (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12801210642895236107149657334557920516422382706602979517413122017485832515127859609038159063181215264786879246412157797712853003545266918507967145885 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472) * (18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 : Int) = (33043029733639377444583012057008052850232547613903462823622680597965137765143211486927760045015200708337121072915862014892263403057715510652148411033015087659294911 : Int) * 39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) + ((q11EdgeS000G038082E0LogK : Rat) * L2.lo)) = N3.frac (33043029733639377444583012057008052850232547613903462823622680597965137765143211486927760045015200708337121072915862014892263403057715510652148411033015087659294911) (18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17356162433025125345264412674733184301101589141727297091783962631175342975554302029037331734047702358889696404948330115633960 : Int) * 3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952 + (351655401843111209044541714746429635919375842747303345838569568766453523984549839165419278509835899971978423567550240161251408236083984375 : Int) * 53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737) * (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) = (-12801210635158817266601210735578002792000930716376710976972448409037302002265882081378062601541991137570489447028632479226747719997735937314119489635 : Int) * 53528577425373785867426866656414548831937855391001226982086567431861252359302071661606079426280645165086165160238299058193737 * 3589139631496519320468405733467697012885902835579566185096598071390387710130264743518662287741726951620209210908525419131934975996497162741011709952 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) = N3.frac (-12801210635158817266601210735578002792000930716376710976972448409037302002265882081378062601541991137570489447028632479226747719997735937314119489635) (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795030381896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12801210635158817266601210735578002792000930716376710976972448409037302002265882081378062601541991137570489447028632479226747719997735937314119489635 : Int) * 795030381896 + (1 : Int) * 39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472) * (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) = (-12801210635109158112881439728748720829065343191512729069703363255519172131914361639322816669880915495736828223225838149543527651689068241844762056803 : Int) * 39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 * 795030381896 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) + ((q11EdgeS000G038082E0LogUp - q11EdgeS000G038082E0LogDown) / q11EdgeS000G038082E0LogDown)) = N3.frac (-12801210635109158112881439728748720829065343191512729069703363255519172131914361639322816669880915495736828223225838149543527651689068241844762056803) (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12801210635109158112881439728748720829065343191512729069703363255519172131914361639322816669880915495736828223225838149543527651689068241844762056803 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472) * (18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 : Int) = (33043029737352068748974233682168549001647655772155551584539864262068066912540102940704703818158300734270466332907410857118669622452485186619631427662179023497256769 : Int) * 39480535946461712525152463068144667141744931191375228036062578785294264811432912178705285165158996467822301319993779610451284735961468790151128809472 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) + ((q11EdgeS000G038082E0LogUp - q11EdgeS000G038082E0LogDown) / q11EdgeS000G038082E0LogDown)) + ((q11EdgeS000G038082E0LogK : Rat) * L2.hi)) = N3.frac (33043029737352068748974233682168549001647655772155551584539864262068066912540102940704703818158300734270466332907410857118669622452485186619631427662179023497256769) (18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1929863343746 : Int) * 18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 ≤ (33043029733639377444583012057008052850232547613903462823622680597965137765143211486927760045015200708337121072915862014892263403057715510652148411033015087659294911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14227316943544233145662008910605716293286875513070231071142775412342773174392495405685640074083833816258134687298052307158595559127292180016480709438677290043047936 rfl
  have hInt115 : (33043029733639377444583012057008052850232547613903462823622680597965137765143211486927760045015200708337121072915862014892263403057715510652148411033015087659294911 : Int) * 1099511627776 < ((1929863343746 : Int)+1) * 18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4598469621502893874769730452179941180155646150297625925423319360613247567753477885094086509949653726763211080673835095591078635190272207377055290561322709956952063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) + ((q11EdgeS000G038082E0LogK : Rat) * L2.lo))) = N3.frac (1929863343746) 1099511627776 := root129_rdn_cert (1929863343746 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1929863343964 : Int)-1) * 18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 < (33043029737352068748974233682168549001647655772155551584539864262068066912540102940704703818158300734270466332907410857118669622452485186619631427662179023497256769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11178891849310455517363807880326981515111195030332764063667855344838227593386802533482152635577297470947898557162592127832683355827139375186084356590942353824415743 rfl
  have hInt119 : (33043029737352068748974233682168549001647655772155551584539864262068066912540102940704703818158300734270466332907410857118669622452485186619631427662179023497256769 : Int) * 1099511627776 ≤ (1929863343964 : Int) * 18825786565047127020431739362785657473442521663367856996566094772956020742145973290779726584033487543021345767971887402749674194317564387393536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7646894715736671503067931482458675958331326633035092932898239428117793148759170757297573948456190072073447210809295274916990838490425012207451643409057646175584256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) + ((q11EdgeS000G038082E0LogUp - q11EdgeS000G038082E0LogDown) / q11EdgeS000G038082E0LogDown)) + ((q11EdgeS000G038082E0LogK : Rat) * L2.hi))) = N3.frac (1929863343964) 1099511627776 := root129_rup_cert (1929863343964 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082E0LogPositive.lo = N3.frac (964931671873) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G038082E0LogPositive.hi = N3.frac (482465835991) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1929863343746 : Int) * 549755813888 = (964931671873 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) + ((q11EdgeS000G038082E0LogK : Rat) * L2.lo))) = q11EdgeS000G038082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1929863343964 : Int) * 274877906944 = (482465835991 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082E0LogY * q11EdgeS000G038082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082E0LogY) * q11EdgeS000G038082E0LogP6) / ((1 : Rat) - (q11EdgeS000G038082E0LogY ^ 2))))) + ((q11EdgeS000G038082E0LogUp - q11EdgeS000G038082E0LogDown) / q11EdgeS000G038082E0LogDown)) + ((q11EdgeS000G038082E0LogK : Rat) * L2.hi))) = q11EdgeS000G038082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082E0LogValue : QI := ⟨((964931671873 : Rat) / 549755813888), ((482465835991 : Rat) / 274877906944)⟩
theorem q11EdgeS000G038082E0LogValue_exact : logI q11EdgeS000G038082E0LogArgument = q11EdgeS000G038082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082E0LogArgument q11EdgeS000G038082E0LogK q11EdgeS000G038082E0LogPositive q11EdgeS000G038082E0LogValue q11EdgeS000G038082E0LogK_exact q11EdgeS000G038082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E0LogArgument = N3.frac (565889222059922913185568908440676887877681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (565889222059922913185568908440676887877681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565889222059922913185568908440676887877680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082E0LogPositive.lo = N3.frac (964931671873) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G038082E0LogPositive.hi = N3.frac (482465835991) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G038082E0LogValue.lo = N3.frac (964931671873) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G038082E0LogValue.hi = N3.frac (482465835991) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (964931671873 : Int) * 549755813888 = (964931671873 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G038082E0LogPositive.lo = q11EdgeS000G038082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482465835991 : Int) * 274877906944 = (482465835991 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G038082E0LogPositive.hi = q11EdgeS000G038082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082E0AtanMagnitude : Rat := ((751959048126466313209 : Rat) / 21137928012500000000)
def q11EdgeS000G038082E0AtanReduced : Rat := ((21137928012500000000 : Rat) / 751959048126466313209)
def q11EdgeS000G038082E0AtanRatio : Rat := ((21137928012500000000 : Rat) / 751959048126466313209)
def q11EdgeS000G038082E0AtanDown : Rat := ((30907797033 : Rat) / 1099511627776)
def q11EdgeS000G038082E0AtanUp : Rat := ((15453898517 : Rat) / 549755813888)
def q11EdgeS000G038082E0AtanIndex : Nat := 0
theorem q11EdgeS000G038082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082E0AtanArgument = q11EdgeS000G038082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082E0AtanArgument = N3.frac (751959048126466313209) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (751959048126466313209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751959048126466313209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082E0AtanMagnitude = N3.frac (751959048126466313209) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751959048126466313209 : Int) * 21137928012500000000 = (751959048126466313209 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082E0AtanArgument = q11EdgeS000G038082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082E0AtanMagnitude = q11EdgeS000G038082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G038082E0AtanMagnitude = N3.frac (751959048126466313209) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (751959048126466313209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730821120113966313208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (751959048126466313209 : Int) = (21137928012500000000 : Int) * 1 * (751959048126466313209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082E0AtanMagnitude) = N3.frac (21137928012500000000) (751959048126466313209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082E0AtanReduced = N3.frac (21137928012500000000) (751959048126466313209) := rfl
  have hInt14 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 751959048126466313209 = (21137928012500000000 : Int) * 751959048126466313209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082E0AtanMagnitude) = q11EdgeS000G038082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082E0AtanIndex_exact : atIdx q11EdgeS000G038082E0AtanReduced = q11EdgeS000G038082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G038082E0AtanReduced = N3.frac (21137928012500000000) (751959048126466313209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751959048126466313209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751959048126466313208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 751959048126466313209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582855624026466313208 rfl
  have hBridge13 : q11EdgeS000G038082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082E0AtanIndex]
theorem q11EdgeS000G038082E0AtanRatio_exact : (q11EdgeS000G038082E0AtanReduced - (q11EdgeS000G038082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082E0AtanReduced * ((q11EdgeS000G038082E0AtanIndex : Rat) / 4)) = q11EdgeS000G038082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G038082E0AtanReduced = N3.frac (21137928012500000000) (751959048126466313209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 751959048126466313209) * (751959048126466313209 : Int) = (21137928012500000000 : Int) * 751959048126466313209 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082E0AtanReduced - ((q11EdgeS000G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (751959048126466313209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751959048126466313209 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082E0AtanReduced * ((q11EdgeS000G038082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082E0AtanReduced * ((q11EdgeS000G038082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (751959048126466313209 : Int) = (21137928012500000000 : Int) * 751959048126466313209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082E0AtanReduced - ((q11EdgeS000G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082E0AtanReduced * ((q11EdgeS000G038082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (751959048126466313209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082E0AtanRatio = N3.frac (21137928012500000000) (751959048126466313209) := rfl
  have hInt35 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751959048126466313209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 751959048126466313209 = (21137928012500000000 : Int) * 751959048126466313209 := rfl
  have hBridge38 : ((q11EdgeS000G038082E0AtanReduced - ((q11EdgeS000G038082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082E0AtanReduced * ((q11EdgeS000G038082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082E0AtanDown_exact : rdn q11EdgeS000G038082E0AtanRatio = q11EdgeS000G038082E0AtanDown := by
  have hBridge1 : q11EdgeS000G038082E0AtanRatio = N3.frac (21137928012500000000) (751959048126466313209) := rfl
  have hInt2 : 0 < (751959048126466313209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (30907797033 : Int) * 751959048126466313209 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215083751024421091103 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((30907797033 : Int)+1) * 751959048126466313209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 536875297102045222105 rfl
  have hBridge5 : (rdn q11EdgeS000G038082E0AtanRatio) = N3.frac (30907797033) 1099511627776 := root129_rdn_cert (30907797033 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30907797033 : Int) * 1099511627776 = (30907797033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082E0AtanRatio) = q11EdgeS000G038082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082E0AtanUp_exact : rup q11EdgeS000G038082E0AtanRatio = q11EdgeS000G038082E0AtanUp := by
  have hBridge1 : q11EdgeS000G038082E0AtanRatio = N3.frac (21137928012500000000) (751959048126466313209) := rfl
  have hInt2 : 0 < (751959048126466313209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((30907797034 : Int)-1) * 751959048126466313209 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215083751024421091102 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (30907797034 : Int) * 751959048126466313209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 536875297102045222106 rfl
  have hBridge5 : (rup q11EdgeS000G038082E0AtanRatio) = N3.frac (30907797034) 1099511627776 := root129_rup_cert (30907797034 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082E0AtanUp = N3.frac (15453898517) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30907797034 : Int) * 549755813888 = (15453898517 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082E0AtanRatio) = q11EdgeS000G038082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082E0AtanH0 : Rat := ((993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G038082E0AtanH1 : Rat := ((821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G038082E0AtanH2 : Rat := ((135970482313200717890283914806939647001790054128990735517645153631610423757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G038082E0AtanH3 : Rat := ((16066643783835402096044612760459270033940128668391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G038082E0AtanH4 : Rat := ((13289586388504022809340135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082E0AtanP1 : Rat := ((955291917433123603089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082E0AtanP2 : Rat := ((912582647513053843373271918778797610341921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082E0AtanP3 : Rat := ((871782827158941572967623403655956867558970119322952872781793969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082E0AtanP4 : Rat := ((832807088541934678141432039579934095412433569648857506203622692823242615334529970241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082E0AtanP5 : Rat := ((795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082E0AtanP6 : Rat := ((760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082E0AtanH6_exact : hsum (-q11EdgeS000G038082E0AtanDown ^ 2) 6 0 = q11EdgeS000G038082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge8 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (-955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082E0AtanH5_exact : hsum (-q11EdgeS000G038082E0AtanDown ^ 2) 5 1 = q11EdgeS000G038082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge8 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (-955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-955291917433123603089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH6)) = q11EdgeS000G038082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E0AtanDown ^ 2) 5 0 q11EdgeS000G038082E0AtanH6 q11EdgeS000G038082E0AtanH5 q11EdgeS000G038082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5ce038bb63670a5 : q11EdgeS000G038082E0AtanH4 = N3.frac (13289586388504022809340135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanH4_exact : hsum (-q11EdgeS000G038082E0AtanDown ^ 2) 4 2 = q11EdgeS000G038082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge8 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (-955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E0AtanH4 = N3.frac (13289586388504022809340135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5ce038bb63670a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955291917433123603089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-955291917433123603089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH5) = N3.frac (-955291917433123603089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-955291917433123603089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13289586388504022809340135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH5)) = N3.frac (13289586388504022809340135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13289586388504022809340135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13289586388504022809340135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH5)) = q11EdgeS000G038082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E0AtanDown ^ 2) 4 1 q11EdgeS000G038082E0AtanH5 q11EdgeS000G038082E0AtanH4 q11EdgeS000G038082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_212e9b55b4fedbbc : q11EdgeS000G038082E0AtanH3 = N3.frac (16066643783835402096044612760459270033940128668391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanH3_exact : hsum (-q11EdgeS000G038082E0AtanDown ^ 2) 3 3 = q11EdgeS000G038082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge8 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (-955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E0AtanH3 = N3.frac (16066643783835402096044612760459270033940128668391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_212e9b55b4fedbbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E0AtanH4 = N3.frac (13289586388504022809340135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5ce038bb63670a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-955291917433123603089 : Int) * (13289586388504022809340135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1410603829218572027988628488549026039304186335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH4) = N3.frac (-1410603829218572027988628488549026039304186335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1410603829218572027988628488549026039304186335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16066643783835402096044612760459270033940128668391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH4)) = N3.frac (16066643783835402096044612760459270033940128668391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16066643783835402096044612760459270033940128668391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16066643783835402096044612760459270033940128668391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH4)) = q11EdgeS000G038082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E0AtanDown ^ 2) 3 2 q11EdgeS000G038082E0AtanH4 q11EdgeS000G038082E0AtanH3 q11EdgeS000G038082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_77693fae010310ee : q11EdgeS000G038082E0AtanH2 = N3.frac (135970482313200717890283914806939647001790054128990735517645153631610423757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanH2_exact : hsum (-q11EdgeS000G038082E0AtanDown ^ 2) 2 4 = q11EdgeS000G038082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge8 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (-955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E0AtanH2 = N3.frac (135970482313200717890283914806939647001790054128990735517645153631610423757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77693fae010310ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E0AtanH3 = N3.frac (16066643783835402096044612760459270033940128668391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_212e9b55b4fedbbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-955291917433123603089 : Int) * (16066643783835402096044612760459270033940128668391 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-15348334946975097525998550053015743385241186086384851543704773584259799 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH3) = N3.frac (-15348334946975097525998550053015743385241186086384851543704773584259799) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-15348334946975097525998550053015743385241186086384851543704773584259799 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135970482313200717890283914806939647001790054128990735517645153631610423757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH3)) = N3.frac (135970482313200717890283914806939647001790054128990735517645153631610423757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135970482313200717890283914806939647001790054128990735517645153631610423757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135970482313200717890283914806939647001790054128990735517645153631610423757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH3)) = q11EdgeS000G038082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E0AtanDown ^ 2) 2 3 q11EdgeS000G038082E0AtanH3 q11EdgeS000G038082E0AtanH2 q11EdgeS000G038082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2fcb861735099b09 : q11EdgeS000G038082E0AtanH1 = N3.frac (821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanH1_exact : hsum (-q11EdgeS000G038082E0AtanDown ^ 2) 1 5 = q11EdgeS000G038082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge8 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (-955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E0AtanH1 = N3.frac (821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2fcb861735099b09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E0AtanH2 = N3.frac (135970482313200717890283914806939647001790054128990735517645153631610423757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77693fae010310ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-955291917433123603089 : Int) * (135970482313200717890283914806939647001790054128990735517645153631610423757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-129891502763284133412428158970887252054005340971198409284964035077003347985488932272201964185373 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH2) = N3.frac (-129891502763284133412428158970887252054005340971198409284964035077003347985488932272201964185373) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-129891502763284133412428158970887252054005340971198409284964035077003347985488932272201964185373 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH2)) = N3.frac (821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH2)) = q11EdgeS000G038082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E0AtanDown ^ 2) 1 4 q11EdgeS000G038082E0AtanH2 q11EdgeS000G038082E0AtanH1 q11EdgeS000G038082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c8bd9e913a3c4735 : q11EdgeS000G038082E0AtanH0 = N3.frac (993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanH0_exact : hsum (-q11EdgeS000G038082E0AtanDown ^ 2) 0 6 = q11EdgeS000G038082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge8 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (-955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082E0AtanH0 = N3.frac (993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8bd9e913a3c4735
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082E0AtanH1 = N3.frac (821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2fcb861735099b09
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-955291917433123603089 : Int) * (821965334321260529321846072398364902365879225084397721201756126906323584381590144962023797578025641 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-261738946762438484042593293065504033281613852862085365473074241787747545715382972911657085084379213315467018080249601683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH1) = N3.frac (-261738946762438484042593293065504033281613852862085365473074241787747545715382972911657085084379213315467018080249601683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-261738946762438484042593293065504033281613852862085365473074241787747545715382972911657085084379213315467018080249601683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH1)) = N3.frac (993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082E0AtanDown ^ 2)) * q11EdgeS000G038082E0AtanH1)) = q11EdgeS000G038082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082E0AtanDown ^ 2) 0 5 q11EdgeS000G038082E0AtanH1 q11EdgeS000G038082E0AtanH0 q11EdgeS000G038082E0AtanH1_exact hBridge33
theorem q11EdgeS000G038082E0AtanP0_exact : (q11EdgeS000G038082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b0a0d1b1b56d7fc : q11EdgeS000G038082E0AtanP1 = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanP1_exact : (q11EdgeS000G038082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G038082E0AtanP1 = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b0a0d1b1b56d7fc
  have hBridge2 : q11EdgeS000G038082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge10 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (955291917433123603089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E0AtanP0 * (q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (955291917433123603089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (955291917433123603089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E0AtanP0 * (q11EdgeS000G038082E0AtanDown ^ 2)) = q11EdgeS000G038082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0AtanDown ^ 2) 0 q11EdgeS000G038082E0AtanP0 q11EdgeS000G038082E0AtanP1 q11EdgeS000G038082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1f556af31f61034 : q11EdgeS000G038082E0AtanP2 = N3.frac (912582647513053843373271918778797610341921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanP2_exact : (q11EdgeS000G038082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G038082E0AtanP2 = N3.frac (912582647513053843373271918778797610341921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1f556af31f61034
  have hBridge2 : q11EdgeS000G038082E0AtanP1 = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b0a0d1b1b56d7fc
  have hBridge3 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge10 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (955291917433123603089 : Int) * (955291917433123603089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (912582647513053843373271918778797610341921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E0AtanP1 * (q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (912582647513053843373271918778797610341921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (912582647513053843373271918778797610341921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (912582647513053843373271918778797610341921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E0AtanP1 * (q11EdgeS000G038082E0AtanDown ^ 2)) = q11EdgeS000G038082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0AtanDown ^ 2) 1 q11EdgeS000G038082E0AtanP1 q11EdgeS000G038082E0AtanP2 q11EdgeS000G038082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cca010692b502545 : q11EdgeS000G038082E0AtanP3 = N3.frac (871782827158941572967623403655956867558970119322952872781793969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanP3_exact : (q11EdgeS000G038082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G038082E0AtanP3 = N3.frac (871782827158941572967623403655956867558970119322952872781793969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cca010692b502545
  have hBridge2 : q11EdgeS000G038082E0AtanP2 = N3.frac (912582647513053843373271918778797610341921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1f556af31f61034
  have hBridge3 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge10 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (912582647513053843373271918778797610341921 : Int) * (955291917433123603089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (871782827158941572967623403655956867558970119322952872781793969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E0AtanP2 * (q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (871782827158941572967623403655956867558970119322952872781793969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (871782827158941572967623403655956867558970119322952872781793969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (871782827158941572967623403655956867558970119322952872781793969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E0AtanP2 * (q11EdgeS000G038082E0AtanDown ^ 2)) = q11EdgeS000G038082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0AtanDown ^ 2) 2 q11EdgeS000G038082E0AtanP2 q11EdgeS000G038082E0AtanP3 q11EdgeS000G038082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bdf202fbd9767bf1 : q11EdgeS000G038082E0AtanP4 = N3.frac (832807088541934678141432039579934095412433569648857506203622692823242615334529970241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanP4_exact : (q11EdgeS000G038082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G038082E0AtanP4 = N3.frac (832807088541934678141432039579934095412433569648857506203622692823242615334529970241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdf202fbd9767bf1
  have hBridge2 : q11EdgeS000G038082E0AtanP3 = N3.frac (871782827158941572967623403655956867558970119322952872781793969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cca010692b502545
  have hBridge3 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge10 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (871782827158941572967623403655956867558970119322952872781793969 : Int) * (955291917433123603089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (832807088541934678141432039579934095412433569648857506203622692823242615334529970241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E0AtanP3 * (q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (832807088541934678141432039579934095412433569648857506203622692823242615334529970241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (832807088541934678141432039579934095412433569648857506203622692823242615334529970241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (832807088541934678141432039579934095412433569648857506203622692823242615334529970241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E0AtanP3 * (q11EdgeS000G038082E0AtanDown ^ 2)) = q11EdgeS000G038082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0AtanDown ^ 2) 3 q11EdgeS000G038082E0AtanP3 q11EdgeS000G038082E0AtanP4 q11EdgeS000G038082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6718a606d5818af : q11EdgeS000G038082E0AtanP5 = N3.frac (795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanP5_exact : (q11EdgeS000G038082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G038082E0AtanP5 = N3.frac (795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6718a606d5818af
  have hBridge2 : q11EdgeS000G038082E0AtanP4 = N3.frac (832807088541934678141432039579934095412433569648857506203622692823242615334529970241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bdf202fbd9767bf1
  have hBridge3 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge10 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (832807088541934678141432039579934095412433569648857506203622692823242615334529970241 : Int) * (955291917433123603089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E0AtanP4 * (q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E0AtanP4 * (q11EdgeS000G038082E0AtanDown ^ 2)) = q11EdgeS000G038082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0AtanDown ^ 2) 4 q11EdgeS000G038082E0AtanP4 q11EdgeS000G038082E0AtanP5 q11EdgeS000G038082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4b6be252f3ef3865 : q11EdgeS000G038082E0AtanP6 = N3.frac (760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanP6_exact : (q11EdgeS000G038082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G038082E0AtanP6 = N3.frac (760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4b6be252f3ef3865
  have hBridge2 : q11EdgeS000G038082E0AtanP5 = N3.frac (795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6718a606d5818af
  have hBridge3 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (30907797033 : Int) * (30907797033 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (955291917433123603089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082E0AtanDown ^ 2) = (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanDown) := pow_two q11EdgeS000G038082E0AtanDown
  have hBridge10 : (q11EdgeS000G038082E0AtanDown ^ 2) = N3.frac (955291917433123603089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (795573880465121920437849205483029691657291683815203237137269310191073810579304234923581105784037865674449 : Int) * (955291917433123603089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082E0AtanP5 * (q11EdgeS000G038082E0AtanDown ^ 2)) = N3.frac (760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082E0AtanP5 * (q11EdgeS000G038082E0AtanDown ^ 2)) = q11EdgeS000G038082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082E0AtanDown ^ 2) 5 q11EdgeS000G038082E0AtanP5 q11EdgeS000G038082E0AtanP6 q11EdgeS000G038082E0AtanP5_exact hBridge19
def q11EdgeS000G038082E0AtanSeries : QI := ⟨((482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Rat) / (5005 * 2 ^ 520)), ((482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G038082E0AtanShifted : QI := ⟨((482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Rat) / (5005 * 2 ^ 520)), ((482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G038082E0AtanPositive : QI := ⟨((505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923 : Rat) / (95462799072265625 * 2 ^ 520)), ((505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G038082E0AtanValue : QI := ⟨((848104583195 : Rat) / 549755813888), ((212026145799 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_3527216bad45663a : q11EdgeS000G038082E0AtanSeries.lo = N3.frac (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67dc77caa7bd5949 : q11EdgeS000G038082E0AtanSeries.hi = N3.frac (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanSeries_exact : atser q11EdgeS000G038082E0AtanRatio = q11EdgeS000G038082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082E0AtanRatio q11EdgeS000G038082E0AtanDown q11EdgeS000G038082E0AtanUp q11EdgeS000G038082E0AtanH0 q11EdgeS000G038082E0AtanP6 q11EdgeS000G038082E0AtanSeries
    q11EdgeS000G038082E0AtanDown_exact q11EdgeS000G038082E0AtanUp_exact q11EdgeS000G038082E0AtanH0_exact q11EdgeS000G038082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E0AtanDown = N3.frac (30907797033) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082E0AtanUp = N3.frac (15453898517) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082E0AtanH0 = N3.frac (993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8bd9e913a3c4735
  have hBridge7 : q11EdgeS000G038082E0AtanP6 = N3.frac (760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4b6be252f3ef3865
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (30907797033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30907797033 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (30907797033 : Int) * (993904464116697368533486287928094067583655116386388967074330778026361586930768476959501803927768685889507254191427535348077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (30719397447111513892918195051170129539406997085542502598123935511543760252323977508578818716596836736046021276929780791065796922855541 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanH0) = N3.frac (30719397447111513892918195051170129539406997085542502598123935511543760252323977508578818716596836736046021276929780791065796922855541) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (30907797033 : Int) * (760005297729236996644345444238526781479678834354558232022944163583409114113297898990419479654231275808838221812859745964772961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (23490089486219992882237931077662605000908656826256713393744479207127958865216147228261220888682453292340214667324502337575143446514424713 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanP6) = N3.frac (23490089486219992882237931077662605000908656826256713393744479207127958865216147228261220888682453292340214667324502337575143446514424713) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23490089486219992882237931077662605000908656826256713393744479207127958865216147228261220888682453292340214667324502337575143446514424713 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (23490089486219992882237931077662605000908656826256713393744479207127958865216147228261220888682453292340214667324502337575143446514424713 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanP6) / (13 : Rat)) = N3.frac (23490089486219992882237931077662605000908656826256713393744479207127958865216147228261220888682453292340214667324502337575143446514424713) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((30719397447111513892918195051170129539406997085542502598123935511543760252323977508578818716596836736046021276929780791065796922855541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (23490089486219992882237931077662605000908656826256713393744479207127958865216147228261220888682453292340214667324502337575143446514424713 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanH0) - ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanP6) / (13 : Rat))) = N3.frac (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((30719397447111513892918195051170129539406997085542502598123935511543760252323977508578818716596836736046021276929780791065796922855541 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (23490089486219992882237931077662605000908656826256713393744479207127958865216147228261220888682453292340214667324502337575143446514424713 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482787145578618842239340854590851758575910449792051108150715445441011550504225272075413203535982580590104496884195666356254456292303553676792057448226444290313 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanH0) + ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanP6) / (13 : Rat))) = N3.frac (482787145578618842239340854590851758575910449792051108150715445441011550504225272075413203535982580590104496884195666356254456292303553676792057448226444290313) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15453898517 : Int) * 1099511627776 - (30907797033 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082E0AtanUp - q11EdgeS000G038082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((482787145578618842239340854590851758575910449792051108150715445441011550504225272075413203535982580590104496884195666356254456292303553676792057448226444290313 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanH0) + ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G038082E0AtanUp - q11EdgeS000G038082E0AtanDown)) = N3.frac (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082E0AtanSeries.lo = N3.frac (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3527216bad45663a
  have hBridge52 : q11EdgeS000G038082E0AtanSeries.hi = N3.frac (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67dc77caa7bd5949
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanH0) - ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanP6) / (13 : Rat))) = q11EdgeS000G038082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanH0) + ((q11EdgeS000G038082E0AtanDown * q11EdgeS000G038082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G038082E0AtanUp - q11EdgeS000G038082E0AtanDown)) = q11EdgeS000G038082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8474b07dd12182a1 : q11EdgeS000G038082E0AtanShifted.lo = N3.frac (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10dcf66c419c20b1 : q11EdgeS000G038082E0AtanShifted.hi = N3.frac (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanShifted_exact : atanS q11EdgeS000G038082E0AtanReduced = q11EdgeS000G038082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082E0AtanReduced q11EdgeS000G038082E0AtanRatio q11EdgeS000G038082E0AtanIndex q11EdgeS000G038082E0AtanSeries q11EdgeS000G038082E0AtanShifted
    q11EdgeS000G038082E0AtanIndex_exact q11EdgeS000G038082E0AtanRatio_exact q11EdgeS000G038082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E0AtanSeries.lo = N3.frac (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3527216bad45663a
  have hBridge5 : q11EdgeS000G038082E0AtanSeries.hi = N3.frac (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67dc77caa7bd5949
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082E0AtanSeries.lo) = N3.frac (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082E0AtanSeries.hi) = N3.frac (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082E0AtanShifted.lo = N3.frac (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8474b07dd12182a1
  have hBridge17 : q11EdgeS000G038082E0AtanShifted.hi = N3.frac (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10dcf66c419c20b1
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082E0AtanSeries.lo) = q11EdgeS000G038082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082E0AtanSeries.hi) = q11EdgeS000G038082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_06d50e5d83afcc1b : q11EdgeS000G038082E0AtanPositive.lo = N3.frac (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_beaf46d94540bebf : q11EdgeS000G038082E0AtanPositive.hi = N3.frac (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082E0AtanPositive_exact : atanP q11EdgeS000G038082E0AtanMagnitude = q11EdgeS000G038082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082E0AtanMagnitude q11EdgeS000G038082E0AtanReduced q11EdgeS000G038082E0AtanShifted q11EdgeS000G038082E0AtanPositive
    q11EdgeS000G038082E0AtanReduced_exact q11EdgeS000G038082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E0AtanMagnitude = N3.frac (751959048126466313209) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (751959048126466313209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 730821120113966313208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082E0AtanShifted.lo = N3.frac (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8474b07dd12182a1
  have hBridge24 : q11EdgeS000G038082E0AtanShifted.hi = N3.frac (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_10dcf66c419c20b1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (482787145594243193733672395708916652711025247152322841854753626051061631087150257628206130464684712635937274199850600146517096439895270795066895316184426621193 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082E0AtanShifted.hi) = N3.frac (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (482787145578618842221253485686462364056587242862250902300015779684793881191042023085924675209766147224343356799910177321152490998463686876859196994410337261303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082E0AtanShifted.lo) = N3.frac (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082E0AtanPositive.lo = N3.frac (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06d50e5d83afcc1b
  have hBridge46 : q11EdgeS000G038082E0AtanPositive.hi = N3.frac (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_beaf46d94540bebf
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082E0AtanShifted.hi) = q11EdgeS000G038082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082E0AtanShifted.lo) = q11EdgeS000G038082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082E0AtanValue_exact : atanI q11EdgeS000G038082E0AtanArgument = q11EdgeS000G038082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082E0AtanArgument q11EdgeS000G038082E0AtanMagnitude q11EdgeS000G038082E0AtanPositive q11EdgeS000G038082E0AtanValue
    q11EdgeS000G038082E0AtanMagnitude_exact q11EdgeS000G038082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E0AtanArgument = N3.frac (751959048126466313209) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (751959048126466313209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751959048126466313209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082E0AtanPositive.lo = N3.frac (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06d50e5d83afcc1b
  have hBridge10 : q11EdgeS000G038082E0AtanPositive.hi = N3.frac (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_beaf46d94540bebf
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1696209166390 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31839458965242453864472688257127802811557378078843163596635234872315571817236326478393349205566203370945710677938689705726747112260049782110219438103361528901416527748661248 rfl
  have hInt13 : (505488743278235862615013766729451562350237405986031283584053484122532966128199736027618748830098911668992574325511916821637368160544465339619086350794520054099297909059624923 : Int) * 1099511627776 < ((1696209166390 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295826940885161347323847600395314872325328490730067621830642231074107421202871596465421987036256802759858046403230073402295900267983078062527966173593176071098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G038082E0AtanPositive.lo) = N3.frac (1696209166390) 1099511627776 := root129_rdn_cert (1696209166390 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1696209166392 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31839461145927155925348794884344441881468127372334944164556631120666872939054555343071549140037158587338428890188589522457156911720621175143701914606166207319828135344603135 rfl
  have hInt17 : (505488743278533873471610039975164577767587203006725594195507907179313034694162650658038299999249869477749926103613206054740510432305739451450697739890218293723222784872013861 : Int) * 1099511627776 ≤ (1696209166392 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 295826938704476645262971493768098233255417741436575841262720834825756120081053367600743787101785847543465328190980173585565490468522506669494483697090371392680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G038082E0AtanPositive.hi) = N3.frac (1696209166392) 1099511627776 := root129_rup_cert (1696209166392 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082E0AtanValue.lo = N3.frac (848104583195) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082E0AtanValue.hi = N3.frac (212026145799) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1696209166390 : Int) * 549755813888 = (848104583195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082E0AtanPositive.lo) = q11EdgeS000G038082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1696209166392 : Int) * 137438953472 = (212026145799 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082E0AtanPositive.hi) = q11EdgeS000G038082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082E0 : EV := ⟨⟨((-208919381225 : Rat) / 1099511627776), ((-104459690481 : Rat) / 549755813888)⟩, ⟨((964931671873 : Rat) / 1099511627776), ((482465835991 : Rat) / 549755813888)⟩, ⟨((848104583195 : Rat) / 549755813888), ((212026145799 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G038082E0AtU_exact : edge q11EdgeS000G038082E0U q11EdgeS000G038082Y = q11EdgeS000G038082E0 := by
  refine q11Edge082_exact q11EdgeS000G038082E0U q11EdgeS000G038082Y q11EdgeS000G038082E0LogArgument q11EdgeS000G038082E0AtanArgument q11EdgeS000G038082E0LogValue q11EdgeS000G038082E0AtanValue q11EdgeS000G038082E0
    q11EdgeS000G038082E0LogArgument_exact q11EdgeS000G038082E0AtanArgument_exact q11EdgeS000G038082E0LogValue_exact q11EdgeS000G038082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082E0U = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge5 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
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
  have hInt17 : 0 < (312772648958280205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312772648958280204999 rfl
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (751959048126466313209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751959048126466313209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082E0LogValue.lo = N3.frac (964931671873) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G038082E0LogValue.hi = N3.frac (482465835991) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (964931671873 : Int) * (1099511627776 : Int) = (964931671873 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.lo) = N3.frac (964931671873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482465835991 : Int) * (549755813888 : Int) = (482465835991 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.hi) = N3.frac (482465835991) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082E0AtanValue.lo = N3.frac (848104583195) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082E0AtanValue.hi = N3.frac (212026145799) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((964931671873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134579955903 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134579955903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751959048126466313209 : Int) * (-134579955903 : Int) * (343897164379930098913068974080000 : Int) = (-101198615537721691198882206422727 : Int) * 312772648958280205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.lo) - (1 : Rat))) = N3.frac (-101198615537721691198882206422727) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (848104583195 : Int) * (1074678638687281559103340544 : Int) = (112044835166545170312109375 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082E0AtanValue.lo) = N3.frac (112044835166545170312109375) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101198615537721691198882206422727 : Int) * 1074678638687281559103340544 + (112044835166545170312109375 : Int) * 343897164379930098913068974080000) * (343897164379930098913068974080000 : Int) = (-65344268284427236699007206422727 : Int) * 343897164379930098913068974080000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E0AtanValue.lo)) = N3.frac (-65344268284427236699007206422727) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482465835991 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67289977897 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67289977897) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751959048126466313209 : Int) * (-67289977897 : Int) * (171948582189965049456534487040000 : Int) = (-50599307727879077476548689141473 : Int) * 312772648958280205000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.hi) - (1 : Rat))) = N3.frac (-50599307727879077476548689141473) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268669659671820389775835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (212026145799 : Int) * (268669659671820389775835136 : Int) = (28011208791669320590546875 : Int) * 62554529791656041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082E0AtanValue.hi) = N3.frac (28011208791669320590546875) (268669659671820389775835136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268669659671820389775835136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-50599307727879077476548689141473 : Int) * 268669659671820389775835136 + (28011208791669320590546875 : Int) * 171948582189965049456534487040000) * (171948582189965049456534487040000 : Int) = (-32672134101210712298598689141473 : Int) * 171948582189965049456534487040000 * 268669659671820389775835136 := rfl
  have hBridge77 : ((q11EdgeS000G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E0AtanValue.hi)) = N3.frac (-32672134101210712298598689141473) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (343897164379930098913068974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-208919381225 : Int) * 343897164379930098913068974080000 ≤ (-65344268284427236699007206422727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44865098916356633532157917134848 rfl
  have hInt80 : (-65344268284427236699007206422727 : Int) * 1099511627776 < ((-208919381225 : Int)+1) * 343897164379930098913068974080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299032065463573465380911056945151 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E0AtanValue.lo))) = N3.frac (-208919381225) 1099511627776 := root129_rdn_cert (-208919381225 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171948582189965049456534487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-208919380962 : Int)-1) * 171948582189965049456534487040000 < (-32672134101210712298598689141473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55075991264197345936752039165951 rfl
  have hInt84 : (-32672134101210712298598689141473 : Int) * 1099511627776 ≤ (-208919380962 : Int) * 171948582189965049456534487040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116872590925767703519782447874048 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E0AtanValue.hi))) = N3.frac (-208919380962) 1099511627776 := root129_rup_cert (-208919380962 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082E0.g.lo = N3.frac (-208919381225) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-208919381225 : Int) * 1099511627776 = (-208919381225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E0AtanValue.lo))) = q11EdgeS000G038082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082E0.g.hi = N3.frac (-104459690481) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-208919380962 : Int) * 549755813888 = (-104459690481 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082E0AtanValue.hi))) = q11EdgeS000G038082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082E0.l.lo = N3.frac (964931671873) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (964931671873 : Int) * 1099511627776 = (964931671873 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.lo) = q11EdgeS000G038082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082E0.l.hi = N3.frac (482465835991) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482465835991 : Int) * 549755813888 = (482465835991 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082E0LogValue.hi) = q11EdgeS000G038082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082E0.a.lo = N3.frac (848104583195) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (848104583195 : Int) * 549755813888 = (848104583195 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082E0AtanValue.lo = q11EdgeS000G038082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082E0.a.hi = N3.frac (212026145799) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212026145799 : Int) * 137438953472 = (212026145799 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G038082E0AtanValue.hi = q11EdgeS000G038082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082E0_exact : edge (q11EdgeS000G038082X) q11EdgeS000G038082Y = q11EdgeS000G038082E0 := by
  rw [q11EdgeS000G038082E0U_exact]
  exact q11EdgeS000G038082E0AtU_exact

end Li2Lean.P0.Q11Data
end
