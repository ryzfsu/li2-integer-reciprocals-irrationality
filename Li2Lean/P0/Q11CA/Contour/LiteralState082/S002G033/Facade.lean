/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.Edges08_08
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

def q11EdgeS002G033082PE : List EV := [q11EdgeS002G033082P00, q11EdgeS002G033082P01, q11EdgeS002G033082P02, q11EdgeS002G033082P03, q11EdgeS002G033082P04, q11EdgeS002G033082P05, q11EdgeS002G033082P06, q11EdgeS002G033082P07, q11EdgeS002G033082P08]
def q11EdgeS002G033082FE : List EV := [q11EdgeS002G033082F00, q11EdgeS002G033082F01, q11EdgeS002G033082F02, q11EdgeS002G033082F03, q11EdgeS002G033082F04]
theorem q11EdgeS002G033082PE_exact : q11PEdges q11EdgeS002G033082X q11EdgeS002G033082Y = q11EdgeS002G033082PE := by
  change [edge (q11EdgeS002G033082X - pinnedEdge 0) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X - pinnedEdge 1) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X - pinnedEdge 2) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X - pinnedEdge 3) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X - pinnedEdge 4) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X - pinnedEdge 5) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X - pinnedEdge 6) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X - pinnedEdge 7) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X - pinnedEdge 8) q11EdgeS002G033082Y] = q11EdgeS002G033082PE
  rw [q11EdgeS002G033082P00_exact, q11EdgeS002G033082P01_exact, q11EdgeS002G033082P02_exact, q11EdgeS002G033082P03_exact, q11EdgeS002G033082P04_exact, q11EdgeS002G033082P05_exact, q11EdgeS002G033082P06_exact, q11EdgeS002G033082P07_exact, q11EdgeS002G033082P08_exact]
  rfl
theorem q11EdgeS002G033082FE_exact : q11FEdges q11EdgeS002G033082X q11EdgeS002G033082Y = q11EdgeS002G033082FE := by
  change [edge (q11EdgeS002G033082X + frequencyEdge 0) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X + frequencyEdge 1) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X + frequencyEdge 2) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X + frequencyEdge 3) q11EdgeS002G033082Y, edge (q11EdgeS002G033082X + frequencyEdge 4) q11EdgeS002G033082Y] = q11EdgeS002G033082FE
  rw [q11EdgeS002G033082F00_exact, q11EdgeS002G033082F01_exact, q11EdgeS002G033082F02_exact, q11EdgeS002G033082F03_exact, q11EdgeS002G033082F04_exact]
  rfl
def q11EdgeS002G033082W : QI := ⟨((-8640262879716748266086944811589950924289100577 : Rat) / 1289749437802537287680000000000000000000000000), ((-4320131434918449784272583689585130461580942869 : Rat) / 644874718901268643840000000000000000000000000)⟩
def q11EdgeS002G033082D : QI := ⟨((84632030290137141994859441511102581521 : Rat) / 495263784116174318469120000000000000000), ((225685417510707351251554543181964831849 : Rat) / 1320703424309798182584320000000000000000)⟩
theorem q11EdgeS002G033082WCore_exact : q11WIcore q11EdgeS002G033082X q11EdgeS002G033082PE q11EdgeS002G033082FE q11EdgeS002G033082E0 q11EdgeS002G033082E2 q11LiteralS002G033082FS48 = q11EdgeS002G033082W := by
  exact q11WICore082_exact q11EdgeS002G033082X q11EdgeS002G033082PE q11EdgeS002G033082FE q11EdgeS002G033082E0 q11EdgeS002G033082E2 q11LiteralS002G033082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS002G033082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS002G033082X = (Li2Lean.P0.Q11Data.N3.frac (45876616752774401) (19218764272370000)) := by unfold q11EdgeS002G033082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS002G033082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-14549877909) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-232798046541) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS002G033082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-333700013469) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-166850006733) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS002G033082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-426140580569) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-213070290283) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS002G033082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-254785208665) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-509570417323) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS002G033082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-583364858787) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-583364857149) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS002G033082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-80850939885) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-646807519077) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS002G033082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-699068897357) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-349534448677) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS002G033082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-92397240781) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-739177926245) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS002G033082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-765983446093) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-765983446065) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS002G033082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (526316389185) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (526316389189) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS002G033082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1865587763471) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (466396940869) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS002G033082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3490142089605) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3490142089743) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS002G033082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2670445412417) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2670445412421) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS002G033082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (922387158495) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (3689548634115) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS002G033082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-234509003) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (-3752143869) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS002G033082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-540629206517) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-270314603255) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS002G033082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (680555782489) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (85069472821) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS002G033082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0019 : q11EdgeGlobals082L11 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L11 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0020 : q11EdgeGlobals082L2 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0021 : q11EdgeGlobals082MLC = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082MLC Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0022 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0023 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0024 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0025 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0026 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0027 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0028 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0029 : ((1 : Int) * (1)) * (2) = (1) * (1) * (2) := rfl
      have hN3W0030 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (2) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := Li2Lean.P0.Q11Data.N3.div hN3W0025 hN3W0028 hN3W0026 hN3W0027 hN3W0029
      have hN3W0031 : ((1 : Rat) / (2 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [hN3W0023, hN3W0024]; exact hN3W0030
      have hN3W0032 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0035 : ((-14549877909 : Int) * (1099511627776) - (-765983446065) * (68719476736)) * (1099511627776) = (533185399521) * (68719476736) * (1099511627776) := rfl
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (-14549877909) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-765983446065) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (533185399521) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0039 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0040 : ((-232798046541 : Int) * (1099511627776) - (-765983446093) * (1099511627776)) * (4294967296) = (2082755467) * (1099511627776) * (1099511627776) := rfl
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (-232798046541) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-765983446093) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2082755467) (4294967296)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (533185399521) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2082755467) (4294967296))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0044 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0045 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0046 : ((-234509003 : Int) * (549755813888) - (-270314603255) * (34359738368)) * (549755813888) = (266562459207) * (34359738368) * (549755813888) := rfl
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-234509003) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (-270314603255) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (266562459207) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0051 : ((-3752143869 : Int) * (1099511627776) - (-540629206517) * (549755813888)) * (1099511627776) = (533124918779) * (549755813888) * (1099511627776) := rfl
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-3752143869) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-540629206517) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (533124918779) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082E0.g q11EdgeS002G033082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (266562459207) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (533124918779) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0055 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0057 : ((533185399521 : Int) * (549755813888) + (266562459207) * (1099511627776)) * (1099511627776) = (1066310317935) * (1099511627776) * (549755813888) := rfl
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (533185399521) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (266562459207) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1066310317935) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0062 : ((2082755467 : Int) * (1099511627776) + (533124918779) * (4294967296)) * (1099511627776) = (1066310318331) * (4294967296) * (1099511627776) := rfl
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (2082755467) (4294967296)) + (Li2Lean.P0.Q11Data.N3.frac (533124918779) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1066310318331) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082E0.g q11EdgeS002G033082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1066310317935) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1066310318331) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0067 : (10076167482832322560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0068 : ((45876616752774401 : Int) * (1257187716482548928405104471)) * (10076167482832322560000000000000000000000000) = (57675519055365498109361066789294539499446871) * (19218764272370000) * (524288000000000000000000000) := rfl
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (45876616752774401) (19218764272370000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (57675519055365498109361066789294539499446871) (10076167482832322560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0072 : (1259520935354040320000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0073 : ((45876616752774401 : Int) * (157148464642155793327314923)) * (1259520935354040320000000000000000000000000) = (7209439885675100081721095704189856099686123) * (19218764272370000) * (65536000000000000000000000) := rfl
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (45876616752774401) (19218764272370000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7209439885675100081721095704189856099686123) (1259520935354040320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0076 : (0 : Int) < (19218764272370000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
      have hN3W0077 : (0 : Int) * (19218764272370000) ≤ (45876616752774401) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45876616752774401 rfl
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (45876616752774401) (19218764272370000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57675519055365498109361066789294539499446871) (10076167482832322560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7209439885675100081721095704189856099686123) (1259520935354040320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
      have hN3W0080 : (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1) (2)), (Li2Lean.P0.Q11Data.N3.frac (1) (2))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031]; rfl
      have hN3W0081 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0082 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0083 : (2000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0084 : ((1 : Int) * (693147180559945309417)) * (2000000000000000000000) = (693147180559945309417) * (2) * (1000000000000000000000) := rfl
      have hN3W0085 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0081  hN3W0082 hN3W0083 hN3W0084
      have hN3W0086 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0087 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0088 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0089 : ((1 : Int) * (346573590279972654709)) * (1000000000000000000000) = (346573590279972654709) * (2) * (500000000000000000000) := rfl
      have hN3W0090 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0086  hN3W0087 hN3W0088 hN3W0089
      have hN3W0091 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0092 : (0 : Int) < (2) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
      have hN3W0093 : (0 : Int) * (2) ≤ (1) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
      have hN3W0094 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0091 hN3W0092 hN3W0093
      have hN3W0095 : (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031, hN3W0020]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0094]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0085, hN3W0090]
      have hN3W0096 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0097 : (2000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0098 : (2000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0099 : ((1 : Int) * (2000000000000000000000) + (693147180559945309417) * (2)) * (2000000000000000000000) = (1693147180559945309417) * (2) * (2000000000000000000000) := rfl
      have hN3W0100 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0096  hN3W0097 hN3W0098 hN3W0099
      have hN3W0101 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0102 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0104 : ((1 : Int) * (1000000000000000000000) + (346573590279972654709) * (2)) * (1000000000000000000000) = (846573590279972654709) * (2) * (1000000000000000000000) := rfl
      have hN3W0105 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0101  hN3W0102 hN3W0103 hN3W0104
      have hN3W0106 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0080, hN3W0095]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0100, hN3W0105]
      have hN3W0107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0110 : ((526316389185 : Int) * (549755813888) - (-3752143869) * (1099511627776)) * (1099511627776) = (533820676923) * (1099511627776) * (549755813888) := rfl
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (526316389185) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-3752143869) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (533820676923) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0115 : ((526316389189 : Int) * (34359738368) - (-234509003) * (1099511627776)) * (1099511627776) = (533820677285) * (1099511627776) * (34359738368) := rfl
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (526316389189) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-234509003) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (533820677285) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (533820676923) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (533820677285) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (10076167482832322560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0120 : (10076167482832322560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0121 : ((57675519055365498109361066789294539499446871 : Int) * (1099511627776) + (533820676923) * (10076167482832322560000000000000000000000000)) * (10076167482832322560000000000000000000000000) = (62567569680928223627357621163989363718196871) * (10076167482832322560000000000000000000000000) * (1099511627776) := rfl
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (57675519055365498109361066789294539499446871) (10076167482832322560000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (533820676923) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (62567569680928223627357621163989363718196871) (10076167482832322560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (1259520935354040320000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0125 : (1259520935354040320000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0126 : ((7209439885675100081721095704189856099686123 : Int) * (1099511627776) + (533820677285) * (1259520935354040320000000000000000000000000)) * (1259520935354040320000000000000000000000000) = (7820946214285121768997187875858862447342373) * (1259520935354040320000000000000000000000000) * (1099511627776) := rfl
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (7209439885675100081721095704189856099686123) (1259520935354040320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (533820677285) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7820946214285121768997187875858862447342373) (1259520935354040320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (62567569680928223627357621163989363718196871) (10076167482832322560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7820946214285121768997187875858862447342373) (1259520935354040320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (10076167482832322560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0131 : (10076167482832322560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0132 : ((62567569680928223627357621163989363718196871 : Int) * (2000000000000000000000) + (1693147180559945309417) * (10076167482832322560000000000000000000000000)) * (10076167482832322560000000000000000000000000) = (71097786963131897664470841009683338491956871) * (10076167482832322560000000000000000000000000) * (2000000000000000000000) := rfl
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (62567569680928223627357621163989363718196871) (10076167482832322560000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (71097786963131897664470841009683338491956871) (10076167482832322560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (1259520935354040320000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0136 : (1259520935354040320000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0137 : ((7820946214285121768997187875858862447342373 : Int) * (1000000000000000000000) + (846573590279972654709) * (1259520935354040320000000000000000000000000)) * (1259520935354040320000000000000000000000000) = (8887223374560581023636970117038286314222373) * (1259520935354040320000000000000000000000000) * (1000000000000000000000) := rfl
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (7820946214285121768997187875858862447342373) (1259520935354040320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8887223374560581023636970117038286314222373) (1259520935354040320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (71097786963131897664470841009683338491956871) (10076167482832322560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8887223374560581023636970117038286314222373) (1259520935354040320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
      have hN3W0140 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 0 0 = (28 : Nat) := by decide +kernel
      have hN3W0141 : (28 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (28) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (28)
      have hN3W0142 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0143 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0144 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0145 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0146 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0147 : ((28 : Int) * (1)) * (750000000000) = (7) * (1) * (3000000000000) := rfl
      have hN3W0148 : (Li2Lean.P0.Q11Data.N3.frac (28) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0143 hN3W0146 hN3W0144 hN3W0145 hN3W0147
      have hN3W0149 : ((28 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := by rw [hN3W0141, hN3W0142]; exact hN3W0148
      have hN3W0150 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0151 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0152 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0153 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0154 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0155 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0156 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := rfl
      have hN3W0157 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0152 hN3W0155 hN3W0153 hN3W0154 hN3W0156
      have hN3W0158 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0150, hN3W0151]; exact hN3W0157
      have hN3W0159 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0160 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0161 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0162 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0163 : ((7 : Int) * (8)) * (93750000000) = (7) * (750000000000) * (1) := rfl
      have hN3W0164 : (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0159 hN3W0162 hN3W0160 hN3W0161 hN3W0163
      have hN3W0165 : (Li2Lean.P0.Q11Data.q11RhoPQ 0) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0140]; change ((28 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0149, hN3W0158]; exact hN3W0164
      have hN3W0166 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0167 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0168 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0169 : ((-14549877909 : Int) * (549755813888) - (-166850006733) * (68719476736)) * (549755813888) = (50450983461) * (68719476736) * (549755813888) := rfl
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (-14549877909) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-166850006733) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (50450983461) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0173 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0174 : ((-232798046541 : Int) * (1099511627776) - (-333700013469) * (1099511627776)) * (68719476736) = (6306372933) * (1099511627776) * (1099511627776) := rfl
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (-232798046541) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-333700013469) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (6306372933) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (50450983461) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (6306372933) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0178 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0179 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0180 : ((7 : Int) * (50450983461)) * (17179869184000000000000) = (117718961409) * (93750000000) * (549755813888) := rfl
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (50450983461) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0183 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0184 : (2147483648000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0185 : ((7 : Int) * (6306372933)) * (2147483648000000000000) = (14714870177) * (93750000000) * (68719476736) := rfl
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6306372933) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0188 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7 rfl
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
      have hN3W0192 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 1 0 = (0 : Nat) := by decide +kernel
      have hN3W0193 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0194 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0195 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0196 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0197 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0198 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0199 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := rfl
      have hN3W0200 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0195 hN3W0198 hN3W0196 hN3W0197 hN3W0199
      have hN3W0201 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0193, hN3W0194]; exact hN3W0200
      have hN3W0202 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0203 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0204 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0205 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0206 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0207 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0208 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := rfl
      have hN3W0209 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0204 hN3W0207 hN3W0205 hN3W0206 hN3W0208
      have hN3W0210 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0202, hN3W0203]; exact hN3W0209
      have hN3W0211 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0212 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0213 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0214 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0215 : ((0 : Int) * (8)) * (1) = (0) * (1) * (1) := rfl
      have hN3W0216 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0211 hN3W0214 hN3W0212 hN3W0213 hN3W0215
      have hN3W0217 : (Li2Lean.P0.Q11Data.q11RhoPQ 1) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0192]; change ((0 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0201, hN3W0210]; exact hN3W0216
      have hN3W0218 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0219 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0221 : ((-333700013469 : Int) * (549755813888) - (-213070290283) * (1099511627776)) * (1099511627776) = (92440567097) * (1099511627776) * (549755813888) := rfl
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (-333700013469) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-213070290283) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (92440567097) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0226 : ((-166850006733 : Int) * (1099511627776) - (-426140580569) * (549755813888)) * (1099511627776) = (92440567103) * (549755813888) * (1099511627776) := rfl
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (-166850006733) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-426140580569) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (92440567103) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (92440567097) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (92440567103) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0231 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0232 : ((0 : Int) * (92440567097)) * (1) = (0) * (1) * (1099511627776) := rfl
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (92440567097) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0236 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0237 : ((0 : Int) * (92440567103)) * (1) = (0) * (1) * (1099511627776) := rfl
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (92440567103) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0240 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
      have hN3W0244 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 2 0 = (107702656325 : Nat) := by decide +kernel
      have hN3W0245 : (107702656325 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (107702656325)
      have hN3W0246 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0247 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0248 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0249 : (120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0250 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0251 : ((107702656325 : Int) * (1)) * (120000000000) = (4308106253) * (1) * (3000000000000) := rfl
      have hN3W0252 : (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0247 hN3W0250 hN3W0248 hN3W0249 hN3W0251
      have hN3W0253 : ((107702656325 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := by rw [hN3W0245, hN3W0246]; exact hN3W0252
      have hN3W0254 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0255 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0256 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0257 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0258 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0259 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0260 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := rfl
      have hN3W0261 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0256 hN3W0259 hN3W0257 hN3W0258 hN3W0260
      have hN3W0262 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0254, hN3W0255]; exact hN3W0261
      have hN3W0263 : (120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0264 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0265 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0266 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0267 : ((4308106253 : Int) * (8)) * (15000000000) = (4308106253) * (120000000000) * (1) := rfl
      have hN3W0268 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0263 hN3W0266 hN3W0264 hN3W0265 hN3W0267
      have hN3W0269 : (Li2Lean.P0.Q11Data.q11RhoPQ 2) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0244]; change ((107702656325 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0253, hN3W0262]; exact hN3W0268
      have hN3W0270 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0272 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0273 : ((-426140580569 : Int) * (1099511627776) - (-509570417323) * (1099511627776)) * (549755813888) = (41714918377) * (1099511627776) * (1099511627776) := rfl
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (-426140580569) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-509570417323) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (41714918377) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0276 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0277 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0278 : ((-213070290283 : Int) * (549755813888) - (-254785208665) * (549755813888)) * (274877906944) = (20857459191) * (549755813888) * (549755813888) := rfl
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (-213070290283) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-254785208665) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (20857459191) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (41714918377) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (20857459191) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0282 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0283 : (8246337208320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0284 : ((4308106253 : Int) * (41714918377)) * (8246337208320000000000) = (179712300703338311381) * (15000000000) * (549755813888) := rfl
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (41714918377) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (179712300703338311381) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0287 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0288 : (1374389534720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0289 : ((4308106253 : Int) * (20857459191)) * (1374389534720000000000) = (29952050120813140441) * (15000000000) * (274877906944) := rfl
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (20857459191) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (29952050120813140441) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0292 : (0 : Int) < (15000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14999999999 rfl
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308106253 rfl
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (179712300703338311381) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (29952050120813140441) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
      have hN3W0296 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 3 0 = (206939134529 : Nat) := by decide +kernel
      have hN3W0297 : (206939134529 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (206939134529)
      have hN3W0298 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0299 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0300 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0301 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0302 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0303 : ((206939134529 : Int) * (1)) * (3000000000000) = (206939134529) * (1) * (3000000000000) := rfl
      have hN3W0304 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0299 hN3W0302 hN3W0300 hN3W0301 hN3W0303
      have hN3W0305 : ((206939134529 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := by rw [hN3W0297, hN3W0298]; exact hN3W0304
      have hN3W0306 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0307 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0308 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0309 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0310 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0311 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0312 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := rfl
      have hN3W0313 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0308 hN3W0311 hN3W0309 hN3W0310 hN3W0312
      have hN3W0314 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0306, hN3W0307]; exact hN3W0313
      have hN3W0315 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0316 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0317 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0318 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0319 : ((206939134529 : Int) * (8)) * (375000000000) = (206939134529) * (3000000000000) * (1) := rfl
      have hN3W0320 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0315 hN3W0318 hN3W0316 hN3W0317 hN3W0319
      have hN3W0321 : (Li2Lean.P0.Q11Data.q11RhoPQ 3) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0296]; change ((206939134529 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0305, hN3W0314]; exact hN3W0320
      have hN3W0322 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0325 : ((-254785208665 : Int) * (1099511627776) - (-583364857149) * (549755813888)) * (1099511627776) = (73794439819) * (549755813888) * (1099511627776) := rfl
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (-254785208665) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-583364857149) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (73794439819) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0329 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0330 : ((-509570417323 : Int) * (1099511627776) - (-583364858787) * (1099511627776)) * (137438953472) = (9224305183) * (1099511627776) * (1099511627776) := rfl
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (-509570417323) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-583364858787) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9224305183) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (73794439819) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (9224305183) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0336 : ((206939134529 : Int) * (73794439819)) * (412316860416000000000000) = (15270957509196235410251) * (375000000000) * (1099511627776) := rfl
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (73794439819) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (15270957509196235410251) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0339 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0340 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0341 : ((206939134529 : Int) * (9224305183)) * (51539607552000000000000) = (1908869731201388963807) * (375000000000) * (137438953472) := rfl
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (9224305183) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1908869731201388963807) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0344 : (0 : Int) < (375000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374999999999 rfl
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206939134529 rfl
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15270957509196235410251) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1908869731201388963807) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
      have hN3W0348 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 4 0 = (260854191850 : Nat) := by decide +kernel
      have hN3W0349 : (260854191850 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (260854191850)
      have hN3W0350 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0351 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0352 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0353 : (60000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0354 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0355 : ((260854191850 : Int) * (1)) * (60000000000) = (5217083837) * (1) * (3000000000000) := rfl
      have hN3W0356 : (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0351 hN3W0354 hN3W0352 hN3W0353 hN3W0355
      have hN3W0357 : ((260854191850 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := by rw [hN3W0349, hN3W0350]; exact hN3W0356
      have hN3W0358 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0359 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0360 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0361 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0362 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0363 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0364 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := rfl
      have hN3W0365 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0360 hN3W0363 hN3W0361 hN3W0362 hN3W0364
      have hN3W0366 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0358, hN3W0359]; exact hN3W0365
      have hN3W0367 : (60000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0368 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0369 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0370 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0371 : ((5217083837 : Int) * (8)) * (7500000000) = (5217083837) * (60000000000) * (1) := rfl
      have hN3W0372 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0367 hN3W0370 hN3W0368 hN3W0369 hN3W0371
      have hN3W0373 : (Li2Lean.P0.Q11Data.q11RhoPQ 4) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0348]; change ((260854191850 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0357, hN3W0366]; exact hN3W0372
      have hN3W0374 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0376 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0377 : ((-583364858787 : Int) * (1099511627776) - (-646807519077) * (1099511627776)) * (549755813888) = (31721330145) * (1099511627776) * (1099511627776) := rfl
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (-583364858787) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-646807519077) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (31721330145) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0380 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0382 : ((-583364857149 : Int) * (137438953472) - (-80850939885) * (1099511627776)) * (1099511627776) = (63442661931) * (1099511627776) * (137438953472) := rfl
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (-583364857149) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-80850939885) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (63442661931) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31721330145) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (63442661931) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0386 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0387 : (274877906944000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0388 : ((5217083837 : Int) * (31721330145)) * (274877906944000000000) = (11032855919174691091) * (7500000000) * (549755813888) := rfl
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (31721330145) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (11032855919174691091) (274877906944000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0392 : (2748779069440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0393 : ((5217083837 : Int) * (63442661931)) * (2748779069440000000000) = (110328562045491769749) * (7500000000) * (1099511627776) := rfl
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (63442661931) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (110328562045491769749) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0396 : (0 : Int) < (7500000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7499999999 rfl
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5217083837 rfl
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11032855919174691091) (274877906944000000000)), (Li2Lean.P0.Q11Data.N3.frac (110328562045491769749) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
      have hN3W0400 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 5 0 = (321658806124 : Nat) := by decide +kernel
      have hN3W0401 : (321658806124 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (321658806124)
      have hN3W0402 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0403 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0404 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0405 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0406 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0407 : ((321658806124 : Int) * (1)) * (750000000000) = (80414701531) * (1) * (3000000000000) := rfl
      have hN3W0408 : (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0403 hN3W0406 hN3W0404 hN3W0405 hN3W0407
      have hN3W0409 : ((321658806124 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := by rw [hN3W0401, hN3W0402]; exact hN3W0408
      have hN3W0410 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0411 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0412 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0413 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0414 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0415 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0416 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := rfl
      have hN3W0417 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0412 hN3W0415 hN3W0413 hN3W0414 hN3W0416
      have hN3W0418 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0410, hN3W0411]; exact hN3W0417
      have hN3W0419 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0420 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0421 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0422 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0423 : ((80414701531 : Int) * (8)) * (93750000000) = (80414701531) * (750000000000) * (1) := rfl
      have hN3W0424 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0419 hN3W0422 hN3W0420 hN3W0421 hN3W0423
      have hN3W0425 : (Li2Lean.P0.Q11Data.q11RhoPQ 5) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0400]; change ((321658806124 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0409, hN3W0418]; exact hN3W0424
      have hN3W0426 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0427 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0428 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0429 : ((-80850939885 : Int) * (549755813888) - (-349534448677) * (137438953472)) * (549755813888) = (26130689137) * (137438953472) * (549755813888) := rfl
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-80850939885) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-349534448677) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (26130689137) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0433 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0434 : ((-646807519077 : Int) * (1099511627776) - (-699068897357) * (1099511627776)) * (137438953472) = (6532672285) * (1099511627776) * (1099511627776) := rfl
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-646807519077) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-699068897357) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (6532672285) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26130689137) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (6532672285) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0438 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0439 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0440 : ((80414701531 : Int) * (26130689137)) * (51539607552000000000000) = (2101291567751198968747) * (93750000000) * (549755813888) := rfl
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26130689137) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2101291567751198968747) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0443 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0444 : (2576980377600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0445 : ((80414701531 : Int) * (6532672285)) * (2576980377600000000000) = (105064578399622153667) * (93750000000) * (137438953472) := rfl
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6532672285) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (105064578399622153667) (2576980377600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0448 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80414701531 rfl
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2101291567751198968747) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (105064578399622153667) (2576980377600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
      have hN3W0452 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 6 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0453 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0454 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0455 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0456 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0457 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0458 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0459 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := rfl
      have hN3W0460 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0455 hN3W0458 hN3W0456 hN3W0457 hN3W0459
      have hN3W0461 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0453, hN3W0454]; exact hN3W0460
      have hN3W0462 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0463 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0464 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0465 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0466 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0467 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0468 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := rfl
      have hN3W0469 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0464 hN3W0467 hN3W0465 hN3W0466 hN3W0468
      have hN3W0470 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0462, hN3W0463]; exact hN3W0469
      have hN3W0471 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0472 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0473 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0474 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0475 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := rfl
      have hN3W0476 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0471 hN3W0474 hN3W0472 hN3W0473 hN3W0475
      have hN3W0477 : (Li2Lean.P0.Q11Data.q11RhoPQ 6) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0452]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0461, hN3W0470]; exact hN3W0476
      have hN3W0478 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0480 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0481 : ((-699068897357 : Int) * (1099511627776) - (-739177926245) * (1099511627776)) * (137438953472) = (5013628611) * (1099511627776) * (1099511627776) := rfl
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-699068897357) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-739177926245) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5013628611) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0484 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0485 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0486 : ((-349534448677 : Int) * (137438953472) - (-92397240781) * (549755813888)) * (549755813888) = (20054514447) * (549755813888) * (137438953472) := rfl
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-349534448677) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-92397240781) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (20054514447) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5013628611) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (20054514447) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0490 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0491 : (4294967296000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0492 : ((93749999999 : Int) * (5013628611)) * (4294967296000000000000) = (156675894092078790463) * (93750000000) * (137438953472) := rfl
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5013628611) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (156675894092078790463) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0495 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0496 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0497 : ((93749999999 : Int) * (20054514447)) * (17179869184000000000000) = (626703576462065161851) * (93750000000) * (549755813888) := rfl
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (20054514447) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (626703576462065161851) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0500 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (156675894092078790463) (4294967296000000000000)), (Li2Lean.P0.Q11Data.N3.frac (626703576462065161851) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
      have hN3W0504 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 7 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0505 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0506 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0507 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0508 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0509 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0510 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0511 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := rfl
      have hN3W0512 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0507 hN3W0510 hN3W0508 hN3W0509 hN3W0511
      have hN3W0513 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0505, hN3W0506]; exact hN3W0512
      have hN3W0514 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0515 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0516 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0517 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0518 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0519 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0520 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := rfl
      have hN3W0521 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0516 hN3W0519 hN3W0517 hN3W0518 hN3W0520
      have hN3W0522 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0514, hN3W0515]; exact hN3W0521
      have hN3W0523 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0524 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0525 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0526 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0527 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := rfl
      have hN3W0528 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0523 hN3W0526 hN3W0524 hN3W0525 hN3W0527
      have hN3W0529 : (Li2Lean.P0.Q11Data.q11RhoPQ 7) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0504]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0513, hN3W0522]; exact hN3W0528
      have hN3W0530 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0533 : ((-92397240781 : Int) * (1099511627776) - (-765983446065) * (137438953472)) * (1099511627776) = (26805519817) * (137438953472) * (1099511627776) := rfl
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-92397240781) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-765983446065) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26805519817) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0537 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0538 : ((-739177926245 : Int) * (1099511627776) - (-765983446093) * (1099511627776)) * (137438953472) = (3350689981) * (1099511627776) * (1099511627776) := rfl
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-739177926245) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-765983446093) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3350689981) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26805519817) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3350689981) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0544 : ((93749999999 : Int) * (26805519817)) * (103079215104000000000000) = (2513017482816944480183) * (93750000000) * (1099511627776) := rfl
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26805519817) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2513017482816944480183) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0547 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0548 : (12884901888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0549 : ((93749999999 : Int) * (3350689981)) * (12884901888000000000000) = (314127185715399310019) * (93750000000) * (137438953472) := rfl
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (3350689981) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (314127185715399310019) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0552 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2513017482816944480183) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (314127185715399310019) (12884901888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
      have hN3W0556 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 0 0 = (2334546252656 : Nat) := by decide +kernel
      have hN3W0557 : (2334546252656 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2334546252656)
      have hN3W0558 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0559 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0560 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0561 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0562 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0563 : ((2334546252656 : Int) * (1)) * (187500000000) = (145909140791) * (1) * (3000000000000) := rfl
      have hN3W0564 : (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0559 hN3W0562 hN3W0560 hN3W0561 hN3W0563
      have hN3W0565 : ((2334546252656 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [hN3W0557, hN3W0558]; exact hN3W0564
      have hN3W0566 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0567 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0568 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0569 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0570 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0571 : ((145909140791 : Int) * (1)) * (187500000000) = (145909140791) * (187500000000) * (1) := rfl
      have hN3W0572 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0567 hN3W0570 hN3W0568 hN3W0569 hN3W0571
      have hN3W0573 : (Li2Lean.P0.Q11Data.q11RhoFQ 0) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0556]; change ((2334546252656 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0565, hN3W0566]; exact hN3W0572
      have hN3W0574 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0576 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0577 : ((1865587763471 : Int) * (1099511627776) - (526316389189) * (1099511627776)) * (549755813888) = (669635687141) * (1099511627776) * (1099511627776) := rfl
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1865587763471) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (526316389189) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (669635687141) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0582 : ((466396940869 : Int) * (1099511627776) - (526316389185) * (274877906944)) * (1099511627776) = (1339271374291) * (274877906944) * (1099511627776) := rfl
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (466396940869) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (526316389185) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1339271374291) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (669635687141) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1339271374291) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0586 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0588 : ((145909140791 : Int) * (669635687141)) * (103079215104000000000000) = (97705967753734197268531) * (187500000000) * (549755813888) := rfl
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (669635687141) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (97705967753734197268531) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0593 : ((145909140791 : Int) * (1339271374291)) * (206158430208000000000000) = (195411935508781576804181) * (187500000000) * (1099511627776) := rfl
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1339271374291) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (195411935508781576804181) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0596 : (0 : Int) < (187500000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187499999999 rfl
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145909140791 rfl
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (97705967753734197268531) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (195411935508781576804181) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
      have hN3W0600 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 1 0 = (652078675810 : Nat) := by decide +kernel
      have hN3W0601 : (652078675810 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (652078675810)
      have hN3W0602 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0603 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0604 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0605 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0606 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0607 : ((652078675810 : Int) * (1)) * (300000000000) = (65207867581) * (1) * (3000000000000) := rfl
      have hN3W0608 : (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0603 hN3W0606 hN3W0604 hN3W0605 hN3W0607
      have hN3W0609 : ((652078675810 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [hN3W0601, hN3W0602]; exact hN3W0608
      have hN3W0610 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0611 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0612 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0613 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0614 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0615 : ((65207867581 : Int) * (1)) * (300000000000) = (65207867581) * (300000000000) * (1) := rfl
      have hN3W0616 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0611 hN3W0614 hN3W0612 hN3W0613 hN3W0615
      have hN3W0617 : (Li2Lean.P0.Q11Data.q11RhoFQ 1) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0600]; change ((652078675810 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0609, hN3W0610]; exact hN3W0616
      have hN3W0618 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0619 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0621 : ((3490142089605 : Int) * (274877906944) - (466396940869) * (1099511627776)) * (1099511627776) = (1624554326129) * (1099511627776) * (274877906944) := rfl
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (3490142089605) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (466396940869) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1624554326129) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0625 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0626 : ((3490142089743 : Int) * (1099511627776) - (1865587763471) * (1099511627776)) * (4294967296) = (6345915337) * (1099511627776) * (1099511627776) := rfl
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (3490142089743) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1865587763471) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (6345915337) (4294967296)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1624554326129) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6345915337) (4294967296))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0631 : (329853488332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0632 : ((65207867581 : Int) * (1624554326129)) * (329853488332800000000000) = (105933723376360520323949) * (300000000000) * (1099511627776) := rfl
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1624554326129) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (105933723376360520323949) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0635 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0636 : (1288490188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0637 : ((65207867581 : Int) * (6345915337)) * (1288490188800000000000) = (413803606975332989797) * (300000000000) * (4294967296) := rfl
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (6345915337) (4294967296)) = (Li2Lean.P0.Q11Data.N3.frac (413803606975332989797) (1288490188800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0640 : (0 : Int) < (300000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299999999999 rfl
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65207867581 rfl
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (105933723376360520323949) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (413803606975332989797) (1288490188800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
      have hN3W0644 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 2 0 = (13375071534 : Nat) := by decide +kernel
      have hN3W0645 : (13375071534 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (13375071534)
      have hN3W0646 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0647 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0648 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0649 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0650 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0651 : ((13375071534 : Int) * (1)) * (500000000000) = (2229178589) * (1) * (3000000000000) := rfl
      have hN3W0652 : (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0647 hN3W0650 hN3W0648 hN3W0649 hN3W0651
      have hN3W0653 : ((13375071534 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [hN3W0645, hN3W0646]; exact hN3W0652
      have hN3W0654 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0655 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0656 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0657 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0658 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0659 : ((2229178589 : Int) * (1)) * (500000000000) = (2229178589) * (500000000000) * (1) := rfl
      have hN3W0660 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0655 hN3W0658 hN3W0656 hN3W0657 hN3W0659
      have hN3W0661 : (Li2Lean.P0.Q11Data.q11RhoFQ 2) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0644]; change ((13375071534 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0653, hN3W0654]; exact hN3W0660
      have hN3W0662 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0665 : ((2670445412417 : Int) * (1099511627776) - (3490142089743) * (549755813888)) * (1099511627776) = (1850748735091) * (549755813888) * (1099511627776) := rfl
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2670445412417) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (3490142089743) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1850748735091) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0670 : ((2670445412421 : Int) * (1099511627776) - (3490142089605) * (549755813888)) * (1099511627776) = (1850748735237) * (549755813888) * (1099511627776) := rfl
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2670445412421) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (3490142089605) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1850748735237) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F03.g q11EdgeS002G033082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1850748735091) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1850748735237) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0676 : ((2229178589 : Int) * (1850748735091)) * (549755813888000000000000) = (4125649453883690166599) * (500000000000) * (1099511627776) := rfl
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1850748735091) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4125649453883690166599) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0681 : ((2229178589 : Int) * (1850748735237)) * (549755813888000000000000) = (4125649454209150240593) * (500000000000) * (1099511627776) := rfl
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1850748735237) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4125649454209150240593) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0684 : (0 : Int) < (500000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499999999999 rfl
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2229178589 rfl
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F03.g q11EdgeS002G033082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4125649453883690166599) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4125649454209150240593) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
      have hN3W0688 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 3 0 = (0 : Nat) := by decide +kernel
      have hN3W0689 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0690 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0691 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0692 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0693 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0694 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0695 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := rfl
      have hN3W0696 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0691 hN3W0694 hN3W0692 hN3W0693 hN3W0695
      have hN3W0697 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0689, hN3W0690]; exact hN3W0696
      have hN3W0698 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0699 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0700 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0701 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0702 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0703 : ((0 : Int) * (1)) * (1) = (0) * (1) * (1) := rfl
      have hN3W0704 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0699 hN3W0702 hN3W0700 hN3W0701 hN3W0703
      have hN3W0705 : (Li2Lean.P0.Q11Data.q11RhoFQ 3) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0688]; change ((0 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0697, hN3W0698]; exact hN3W0704
      have hN3W0706 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0707 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0708 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0709 : ((922387158495 : Int) * (549755813888) - (2670445412421) * (137438953472)) * (549755813888) = (1019103221559) * (137438953472) * (549755813888) := rfl
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (922387158495) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (2670445412421) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1019103221559) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0712 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0713 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0714 : ((3689548634115 : Int) * (549755813888) - (2670445412417) * (549755813888)) * (274877906944) = (509551610849) * (549755813888) * (549755813888) := rfl
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (3689548634115) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2670445412417) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (509551610849) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F04.g q11EdgeS002G033082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1019103221559) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (509551610849) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0718 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0719 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0720 : ((0 : Int) * (1019103221559)) * (1) = (0) * (1) * (549755813888) := rfl
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1019103221559) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0723 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0724 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0725 : ((0 : Int) * (509551610849)) * (1) = (0) * (1) * (274877906944) := rfl
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (509551610849) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0728 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F04.g q11EdgeS002G033082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0733 : (1259520935354040320000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0734 : (1259520935354040320000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0735 : ((1066310317935 : Int) * (1259520935354040320000000000000000000000000) - (8887223374560581023636970117038286314222373) * (1099511627776)) * (1259520935354040320000000000000000000000000) = (-7665735456565803246683037474101579771253623) * (1099511627776) * (1259520935354040320000000000000000000000000) := rfl
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (1066310317935) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (8887223374560581023636970117038286314222373) (1259520935354040320000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7665735456565803246683037474101579771253623) (1259520935354040320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0738 : (10076167482832322560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0739 : (10076167482832322560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0740 : ((1066310318331 : Int) * (10076167482832322560000000000000000000000000) - (71097786963131897664470841009683338491956871) * (1099511627776)) * (10076167482832322560000000000000000000000000) = (-61325883615544643956673566420144764273206871) * (1099511627776) * (10076167482832322560000000000000000000000000) := rfl
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (1066310318331) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (71097786963131897664470841009683338491956871) (10076167482832322560000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-61325883615544643956673566420144764273206871) (10076167482832322560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082E0.g q11EdgeS002G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7665735456565803246683037474101579771253623) (1259520935354040320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-61325883615544643956673566420144764273206871) (10076167482832322560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0746 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0747 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0748 : ((0 : Int) * (17179869184000000000000) + (117718961409) * (1)) * (17179869184000000000000) = (117718961409) * (1) * (17179869184000000000000) := rfl
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0751 : (2147483648000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0752 : (2147483648000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0753 : ((0 : Int) * (2147483648000000000000) + (14714870177) * (1)) * (2147483648000000000000) = (14714870177) * (1) * (2147483648000000000000) := rfl
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0757 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0758 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0759 : ((117718961409 : Int) * (1) + (0) * (17179869184000000000000)) * (17179869184000000000000) = (117718961409) * (17179869184000000000000) * (1) := rfl
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (2147483648000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0762 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0763 : (2147483648000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0764 : ((14714870177 : Int) * (1) + (0) * (2147483648000000000000)) * (2147483648000000000000) = (14714870177) * (2147483648000000000000) * (1) := rfl
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0768 : (8246337208320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0769 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0770 : ((117718961409 : Int) * (8246337208320000000000) + (179712300703338311381) * (17179869184000000000000)) * (206158430208000000000000) = (4492807518996085321433) * (17179869184000000000000) * (8246337208320000000000) := rfl
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (117718961409) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (179712300703338311381) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4492807518996085321433) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (2147483648000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0773 : (1374389534720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0774 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0775 : ((14714870177 : Int) * (1374389534720000000000) + (29952050120813140441) * (2147483648000000000000)) * (34359738368000000000000) = (748801253255766433857) * (2147483648000000000000) * (1374389534720000000000) := rfl
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (14714870177) (2147483648000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (29952050120813140441) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (748801253255766433857) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4492807518996085321433) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (748801253255766433857) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0780 : (137438953472000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0781 : ((4492807518996085321433 : Int) * (412316860416000000000000) + (15270957509196235410251) * (206158430208000000000000)) * (137438953472000000000000) = (8085524182396135351039) * (206158430208000000000000) * (412316860416000000000000) := rfl
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (4492807518996085321433) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (15270957509196235410251) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8085524182396135351039) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0784 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0785 : (20615843020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0786 : ((748801253255766433857 : Int) * (51539607552000000000000) + (1908869731201388963807) * (34359738368000000000000)) * (20615843020800000000000) = (1212828644434015445837) * (34359738368000000000000) * (51539607552000000000000) := rfl
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (748801253255766433857) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1908869731201388963807) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1212828644434015445837) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8085524182396135351039) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1212828644434015445837) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (137438953472000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0790 : (274877906944000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0791 : (137438953472000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0792 : ((8085524182396135351039 : Int) * (274877906944000000000) + (11032855919174691091) * (137438953472000000000000)) * (137438953472000000000000) = (13601952141983480896539) * (137438953472000000000000) * (274877906944000000000) := rfl
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (8085524182396135351039) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (11032855919174691091) (274877906944000000000)) = (Li2Lean.P0.Q11Data.N3.frac (13601952141983480896539) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (20615843020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0795 : (2748779069440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0796 : (41231686041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0797 : ((1212828644434015445837 : Int) * (2748779069440000000000) + (110328562045491769749) * (20615843020800000000000)) * (41231686041600000000000) = (4080585719550407437909) * (20615843020800000000000) * (2748779069440000000000) := rfl
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (1212828644434015445837) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (110328562045491769749) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4080585719550407437909) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13601952141983480896539) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4080585719550407437909) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (137438953472000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0801 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0803 : ((13601952141983480896539 : Int) * (51539607552000000000000) + (2101291567751198968747) * (137438953472000000000000)) * (412316860416000000000000) = (57616188967960034439593) * (137438953472000000000000) * (51539607552000000000000) := rfl
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (13601952141983480896539) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2101291567751198968747) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (57616188967960034439593) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (41231686041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0806 : (2576980377600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0807 : (13743895347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0808 : ((4080585719550407437909 : Int) * (2576980377600000000000) + (105064578399622153667) * (41231686041600000000000)) * (13743895347200000000000) = (1920539657981453965527) * (41231686041600000000000) * (2576980377600000000000) := rfl
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (4080585719550407437909) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (105064578399622153667) (2576980377600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1920539657981453965527) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57616188967960034439593) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1920539657981453965527) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0812 : (4294967296000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0814 : ((57616188967960034439593 : Int) * (4294967296000000000000) + (156675894092078790463) * (412316860416000000000000)) * (412316860416000000000000) = (72657074800799598324041) * (412316860416000000000000) * (4294967296000000000000) := rfl
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (57616188967960034439593) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (156675894092078790463) (4294967296000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (72657074800799598324041) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (13743895347200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0817 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0818 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0819 : ((1920539657981453965527 : Int) * (17179869184000000000000) + (626703576462065161851) * (13743895347200000000000)) * (68719476736000000000000) = (12109512595755530475039) * (13743895347200000000000) * (17179869184000000000000) := rfl
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (1920539657981453965527) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (626703576462065161851) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12109512595755530475039) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (72657074800799598324041) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (12109512595755530475039) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0825 : ((72657074800799598324041 : Int) * (103079215104000000000000) + (2513017482816944480183) * (412316860416000000000000)) * (412316860416000000000000) = (82709144732067376244773) * (412316860416000000000000) * (103079215104000000000000) := rfl
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (72657074800799598324041) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2513017482816944480183) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (82709144732067376244773) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0828 : (12884901888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0830 : ((12109512595755530475039 : Int) * (12884901888000000000000) + (314127185715399310019) * (68719476736000000000000)) * (206158430208000000000000) = (41354572758712980385421) * (68719476736000000000000) * (12884901888000000000000) := rfl
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (12109512595755530475039) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (314127185715399310019) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41354572758712980385421) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (82709144732067376244773) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41354572758712980385421) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0836 : ((2 : Int) * (82709144732067376244773)) * (206158430208000000000000) = (82709144732067376244773) * (1) * (412316860416000000000000) := rfl
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (82709144732067376244773) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (82709144732067376244773) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0841 : ((2 : Int) * (41354572758712980385421)) * (103079215104000000000000) = (41354572758712980385421) * (1) * (206158430208000000000000) := rfl
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41354572758712980385421) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41354572758712980385421) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0844 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (82709144732067376244773) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41354572758712980385421) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (1259520935354040320000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0850 : (241828019587975741440000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0851 : ((-7665735456565803246683037474101579771253623 : Int) * (103079215104000000000000) - (41354572758712980385421) * (1259520935354040320000000000000000000000000)) * (241828019587975741440000000000000000000000000) = (-1568840712718529572002631684678518668863898741) * (1259520935354040320000000000000000000000000) * (103079215104000000000000) := rfl
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-7665735456565803246683037474101579771253623) (1259520935354040320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (41354572758712980385421) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1568840712718529572002631684678518668863898741) (241828019587975741440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (10076167482832322560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0855 : (483656039175951482880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0856 : ((-61325883615544643956673566420144764273206871 : Int) * (206158430208000000000000) - (82709144732067376244773) * (10076167482832322560000000000000000000000000)) * (483656039175951482880000000000000000000000000) = (-3137681421819450513291997422097713090631507933) * (10076167482832322560000000000000000000000000) * (206158430208000000000000) := rfl
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-61325883615544643956673566420144764273206871) (10076167482832322560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (82709144732067376244773) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3137681421819450513291997422097713090631507933) (483656039175951482880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082E0.g q11EdgeS002G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1568840712718529572002631684678518668863898741) (241828019587975741440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-3137681421819450513291997422097713090631507933) (483656039175951482880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (97705967753734197268531) * (1)) * (103079215104000000000000) = (97705967753734197268531) * (1) * (103079215104000000000000) := rfl
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (97705967753734197268531) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (97705967753734197268531) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (195411935508781576804181) * (1)) * (206158430208000000000000) = (195411935508781576804181) * (1) * (206158430208000000000000) := rfl
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (195411935508781576804181) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (195411935508781576804181) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (97705967753734197268531) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (195411935508781576804181) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0873 : (329853488332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0874 : (1649267441664000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0875 : ((97705967753734197268531 : Int) * (329853488332800000000000) + (105933723376360520323949) * (103079215104000000000000)) * (1649267441664000000000000) = (2092964100941549757916241) * (103079215104000000000000) * (329853488332800000000000) := rfl
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (97705967753734197268531) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (105933723376360520323949) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2092964100941549757916241) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0878 : (1288490188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0879 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0880 : ((195411935508781576804181 : Int) * (1288490188800000000000) + (413803606975332989797) * (206158430208000000000000)) * (68719476736000000000000) = (87206837541611618390567) * (206158430208000000000000) * (1288490188800000000000) := rfl
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (195411935508781576804181) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (413803606975332989797) (1288490188800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (87206837541611618390567) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2092964100941549757916241) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (87206837541611618390567) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (1649267441664000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0885 : (824633720832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0886 : ((2092964100941549757916241 : Int) * (549755813888000000000000) + (4125649453883690166599) * (1649267441664000000000000)) * (824633720832000000000000) = (1052670524651600414208019) * (1649267441664000000000000) * (549755813888000000000000) := rfl
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (2092964100941549757916241) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (4125649453883690166599) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1052670524651600414208019) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0890 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0891 : ((87206837541611618390567 : Int) * (549755813888000000000000) + (4125649454209150240593) * (68719476736000000000000)) * (549755813888000000000000) = (701780349787102097365129) * (68719476736000000000000) * (549755813888000000000000) := rfl
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (87206837541611618390567) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (4125649454209150240593) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (701780349787102097365129) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F03.g q11EdgeS002G033082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1052670524651600414208019) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (701780349787102097365129) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (824633720832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0895 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0896 : (824633720832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0897 : ((1052670524651600414208019 : Int) * (1) + (0) * (824633720832000000000000)) * (824633720832000000000000) = (1052670524651600414208019) * (824633720832000000000000) * (1) := rfl
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (1052670524651600414208019) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1052670524651600414208019) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0900 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0901 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0902 : ((701780349787102097365129 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (701780349787102097365129) * (549755813888000000000000) * (1) := rfl
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (701780349787102097365129) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (701780349787102097365129) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F03.g q11EdgeS002G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F04.g q11EdgeS002G033082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1052670524651600414208019) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (701780349787102097365129) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (241828019587975741440000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0906 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0907 : (3869248313407611863040000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0908 : ((-1568840712718529572002631684678518668863898741 : Int) * (549755813888000000000000) - (701780349787102097365129) * (241828019587975741440000000000000000000000000)) * (3869248313407611863040000000000000000000000000) = (-30040666899177508060981963280501874530679801731) * (241828019587975741440000000000000000000000000) * (549755813888000000000000) := rfl
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-1568840712718529572002631684678518668863898741) (241828019587975741440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (701780349787102097365129) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-30040666899177508060981963280501874530679801731) (3869248313407611863040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (483656039175951482880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0911 : (824633720832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0912 : (1934624156703805931520000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0913 : ((-3137681421819450513291997422097713090631507933 : Int) * (824633720832000000000000) - (1052670524651600414208019) * (483656039175951482880000000000000000000000000)) * (1934624156703805931520000000000000000000000000) = (-15020333435050160620346037648150878611305328607) * (483656039175951482880000000000000000000000000) * (824633720832000000000000) := rfl
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-3137681421819450513291997422097713090631507933) (483656039175951482880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1052670524651600414208019) (824633720832000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-15020333435050160620346037648150878611305328607) (1934624156703805931520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082E0.g q11EdgeS002G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F03.g q11EdgeS002G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F04.g q11EdgeS002G033082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-30040666899177508060981963280501874530679801731) (3869248313407611863040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-15020333435050160620346037648150878611305328607) (1934624156703805931520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0917 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0919 : ((4462013570425458314171 : Int) * (137438953472) - (85069472821) * (51539607552000000000000)) * (51539607552000000000000) = (-27439038737449541685829) * (51539607552000000000000) * (137438953472) := rfl
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (85069472821) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-27439038737449541685829) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (680555782489) * (103079215104000000000000)) * (103079215104000000000000) = (-54878077467408280545961) * (103079215104000000000000) * (1099511627776) := rfl
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (680555782489) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-54878077467408280545961) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS002G033082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-27439038737449541685829) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-54878077467408280545961) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0930 : ((2 : Int) * (-27439038737449541685829)) * (25769803776000000000000) = (-27439038737449541685829) * (1) * (51539607552000000000000) := rfl
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-27439038737449541685829) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-27439038737449541685829) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0935 : ((2 : Int) * (-54878077467408280545961)) * (51539607552000000000000) = (-54878077467408280545961) * (1) * (103079215104000000000000) := rfl
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-54878077467408280545961) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-54878077467408280545961) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0938 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS002G033082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-27439038737449541685829) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-54878077467408280545961) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (3869248313407611863040000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0944 : (1289749437802537287680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0945 : ((-30040666899177508060981963280501874530679801731 : Int) * (51539607552000000000000) - (-54878077467408280545961) * (3869248313407611863040000000000000000000000000)) * (1289749437802537287680000000000000000000000000) = (-8640262879716748266086944811589950924289100577) * (3869248313407611863040000000000000000000000000) * (51539607552000000000000) := rfl
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-30040666899177508060981963280501874530679801731) (3869248313407611863040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-54878077467408280545961) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-8640262879716748266086944811589950924289100577) (1289749437802537287680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (1934624156703805931520000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0949 : (644874718901268643840000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0950 : ((-15020333435050160620346037648150878611305328607 : Int) * (25769803776000000000000) - (-27439038737449541685829) * (1934624156703805931520000000000000000000000000)) * (644874718901268643840000000000000000000000000) = (-4320131434918449784272583689585130461580942869) * (1934624156703805931520000000000000000000000000) * (25769803776000000000000) := rfl
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-15020333435050160620346037648150878611305328607) (1934624156703805931520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-27439038737449541685829) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4320131434918449784272583689585130461580942869) (644874718901268643840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082E0.g q11EdgeS002G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F03.g q11EdgeS002G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F04.g q11EdgeS002G033082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS002G033082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8640262879716748266086944811589950924289100577) (1289749437802537287680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4320131434918449784272583689585130461580942869) (644874718901268643840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS002G033082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8640262879716748266086944811589950924289100577) (1289749437802537287680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4320131434918449784272583689585130461580942869) (644874718901268643840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS002G033082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082E0.g q11EdgeS002G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F03.g q11EdgeS002G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F04.g q11EdgeS002G033082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS002G033082FS48.v))) q11EdgeS002G033082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082E0.g q11EdgeS002G033082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS002G033082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F00.g q11EdgeS002G033082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P00.g q11EdgeS002G033082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P01.g q11EdgeS002G033082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P02.g q11EdgeS002G033082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P03.g q11EdgeS002G033082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P04.g q11EdgeS002G033082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P05.g q11EdgeS002G033082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P06.g q11EdgeS002G033082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082P07.g q11EdgeS002G033082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F01.g q11EdgeS002G033082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F02.g q11EdgeS002G033082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F03.g q11EdgeS002G033082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS002G033082F04.g q11EdgeS002G033082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS002G033082FS48.v))) = q11EdgeS002G033082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS002G033082DCore_exact : q11DIcore q11EdgeS002G033082Xp q11EdgeS002G033082Yp q11EdgeS002G033082PE q11EdgeS002G033082FE q11EdgeS002G033082E0 q11EdgeS002G033082E2 q11LiteralS002G033082FS48 = q11EdgeS002G033082D := by
  refine q11DICore082_exact q11EdgeS002G033082Xp q11EdgeS002G033082Yp q11EdgeS002G033082PE q11EdgeS002G033082FE q11EdgeS002G033082E0 q11EdgeS002G033082E2 q11LiteralS002G033082FS48 q11EdgeGlobals082L11 q11EdgeS002G033082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS002G033082Xp = N3.frac (-6809224471875) (30750022835792) := rfl
  have hBridge6 : q11EdgeS002G033082Yp = N3.frac (108363992997713) (96093821361850) := rfl
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := rfl
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := rfl
  have hBridge9 : q11LiteralS002G033082FS48.c0 = N3.frac (-20046320906033622909285328128941269866126073322708179165944605110942917881729684747519663069484589972518743037819937609236481453765923621063887833481443555423991515249180093721889263500295444807167379500818157480465824798906873679913068637236286621082216190754995604661112708872561113903703449334017779293770489557705175623868239034992229261760008442904670872317138642335357395404586499558499841669585867369509102977950587703360358853336393385480096589119541832482649085041053810190941982230143004978902259103397070405925256490367923247803339809590911769636983271030678275997601641910015679) (41574025564319802998790858607510799497973161633512311951193564999331010225738166466618737451171189603141482977074786806607165528502624100892579722093879133417605877501925381454997976417179186306527820378724404911610204723113512036572612835994358647180138542769567408088628919211088374606238612500310144433997584659808901371830786497165879030378610052706124217501320459076246356271971554373600573167901414943992143555838597883360433438687313126421310212503488342495785431994433738716113131937845145867106371106993873088713931185114608261202388737039637905102306051484749600635210858089984321) := rfl
  have hBridge10 : q11LiteralS002G033082FS48.c1 = N3.frac (-50069765793647189231249803022414378527456505560731614577293647933343498348523338853318036171931182064212124885417924793051893858645203676685969570272755829004616564659633566152902649758192403243972551713809265937291620839134380419074353841581617611867673547371219781558126743459840136991705741010309464045631967679229552156961314199407241442138947683543537496097235617971435846319741669666283163469217144884484174998965036427966484813478109820488295048024256609693122932762101821628269349675186295518674536466200743419170501730590114372971582344229618355729319934666552041235521475079002104319630085452) (79900139717414645731403853971578484193058113103127764860411705018739414227783580229896379356496613615752673215406345645235643751682088097402640539021978781638734037367572630699299887613713116408428481360207739558984355034047539347647568835962884231129781287324655729229412522299283238022503341283212147939238719563480969435664260026896901617046580875520858274640960071219269016564816117601628951071621778281596661314892297511496260268672119646605680178826665421075279105771614945034655869412204227287637508902549629474986532013197140601416491747711747985110179207197235141660361629688128084696827351077) := rfl
  have hBridge11 : q11LiteralS002G033082FS48.s0 = N3.frac (36421760250639120120442128727502252081832392670036549399494761409345832687735678853133851268201648711240859935151727871701267104288241814649020429863882701281123267320300083806552555428529622967709023773035699299821285840819689073810683729324130768823939736768522316006047772975748889628176458851255289056367728527123856876275527313754247315725269384230140693227696415023590738649284636906003380735415378972053812083213374029968606422713917487313167834912796629908922173671744419311016320805320593540423997364491723205833524348695080187817448089104969216807117167601002437240140629125000000) (41574025564319802998790858607510799497973161633512311951193564999331010225738166466618737451171189603141482977074786806607165528502624100892579722093879133417605877501925381454997976417179186306527820378724404911610204723113512036572612835994358647180138542769567408088628919211088374606238612500310144433997584659808901371830786497165879030378610052706124217501320459076246356271971554373600573167901414943992143555838597883360433438687313126421310212503488342495785431994433738716113131937845145867106371106993873088713931185114608261202388737039637905102306051484749600635210858089984321) := rfl
  have hBridge12 : q11LiteralS002G033082FS48.s1 = N3.frac (62265968877322540210283938586642361211562709282524161780779604669225450937090860409535468350857744194307855741791767578784749536227478412013485927299639872736960041803307896693027817662358085006130718608673422818635803543500882684935356862606230200394263880730374069399128080962395604044329927463389838748599814952031218012044313136774939132494218246291499891639438956214242646610206920509160095803126387281256147744145196327203121250534871310337002147347361403777746018817898304793852587747243159212540052899537943068501862576658042137510639709345121424937116645495759517965717496563936414219048828125) (79900139717414645731403853971578484193058113103127764860411705018739414227783580229896379356496613615752673215406345645235643751682088097402640539021978781638734037367572630699299887613713116408428481360207739558984355034047539347647568835962884231129781287324655729229412522299283238022503341283212147939238719563480969435664260026896901617046580875520858274640960071219269016564816117601628951071621778281596661314892297511496260268672119646605680178826665421075279105771614945034655869412204227287637508902549629474986532013197140601416491747711747985110179207197235141660361629688128084696827351077) := rfl
  have hBridge13 : q11LiteralS002G033082FS48.v.lo = N3.frac (680555782489) (1099511627776) := rfl
  have hBridge14 : q11LiteralS002G033082FS48.v.hi = N3.frac (85069472821) (137438953472) := rfl
  have hBridge15 : q11LiteralS002G033082FS48.d.lo = N3.frac (270414683725) (1099511627776) := rfl
  have hBridge16 : q11LiteralS002G033082FS48.d.hi = N3.frac (270414684637) (1099511627776) := rfl
  have hBridge17 : q11EdgeS002G033082P00.g.lo = N3.frac (-14549877909) (68719476736) := rfl
  have hBridge18 : q11EdgeS002G033082P00.g.hi = N3.frac (-232798046541) (1099511627776) := rfl
  have hBridge19 : q11EdgeS002G033082P00.l.lo = N3.frac (1679451936535) (2199023255552) := rfl
  have hBridge20 : q11EdgeS002G033082P00.l.hi = N3.frac (1679451936537) (2199023255552) := rfl
  have hBridge21 : q11EdgeS002G033082P00.a.lo = N3.frac (406338047773) (274877906944) := rfl
  have hBridge22 : q11EdgeS002G033082P00.a.hi = N3.frac (812676095547) (549755813888) := rfl
  have hBridge23 : (q11EdgeS002G033082PE.getD 0 dflt).g.lo = q11EdgeS002G033082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS002G033082PE.getD 0 dflt).g.lo = N3.frac (-14549877909) (68719476736) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS002G033082PE.getD 0 dflt).g.hi = q11EdgeS002G033082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS002G033082PE.getD 0 dflt).g.hi = N3.frac (-232798046541) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS002G033082PE.getD 0 dflt).l.lo = q11EdgeS002G033082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS002G033082PE.getD 0 dflt).l.lo = N3.frac (1679451936535) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS002G033082PE.getD 0 dflt).l.hi = q11EdgeS002G033082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS002G033082PE.getD 0 dflt).l.hi = N3.frac (1679451936537) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS002G033082PE.getD 0 dflt).a.lo = q11EdgeS002G033082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS002G033082PE.getD 0 dflt).a.lo = N3.frac (406338047773) (274877906944) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS002G033082PE.getD 0 dflt).a.hi = q11EdgeS002G033082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS002G033082PE.getD 0 dflt).a.hi = N3.frac (812676095547) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (30750022835792 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30750022835791 rfl
  have hInt36 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt37 : (-6809224471875 : Int) * 1 < (0 : Int) * 30750022835792 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6809224471874 rfl
  have hBridge38 : q11EdgeS002G033082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (-6809224471875 : Int) * (1679451936537 : Int) * (67620015324661666948317184 : Int) = (-11435765225605599841396875 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge43 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) = N3.frac (-11435765225605599841396875) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (-6809224471875 : Int) * (1679451936535 : Int) * (67620015324661666948317184 : Int) = (-11435765225591981392453125 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge48 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) = N3.frac (-11435765225591981392453125) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt50 : 0 < (96093821361850 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96093821361849 rfl
  have hInt51 : (0 : Int) * 96093821361850 ≤ (108363992997713 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108363992997713 rfl
  have hBridge52 : (0 : Rat) ≤ q11EdgeS002G033082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (26414068486195963651686400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : (108363992997713 : Int) * (406338047773 : Int) * (26414068486195963651686400 : Int) = (44032413363577742473743149 : Int) * 96093821361850 * 274877906944 := rfl
  have hBridge57 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo) = N3.frac (44032413363577742473743149) (26414068486195963651686400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (52828136972391927303372800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : (108363992997713 : Int) * (812676095547 : Int) * (52828136972391927303372800 : Int) = (88064826727263848940484011 : Int) * 96093821361850 * 549755813888 := rfl
  have hBridge62 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi) = N3.frac (88064826727263848940484011) (52828136972391927303372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (26414068486195963651686400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : ((-11435765225605599841396875 : Int) * 26414068486195963651686400 + (44032413363577742473743149 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2532180324628835522284639661 : Int) * 67620015324661666948317184 * 26414068486195963651686400 := rfl
  have hBridge67 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) = N3.frac (2532180324628835522284639661) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (52828136972391927303372800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : ((-11435765225591981392453125 : Int) * 52828136972391927303372800 + (88064826727263848940484011 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2532180324632643631284160227 : Int) * 67620015324661666948317184 * 52828136972391927303372800 := rfl
  have hBridge72 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) = N3.frac (2532180324632643631284160227) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS002G033082P01.g.lo = N3.frac (-333700013469) (1099511627776) := rfl
  have hBridge74 : q11EdgeS002G033082P01.g.hi = N3.frac (-166850006733) (549755813888) := rfl
  have hBridge75 : q11EdgeS002G033082P01.l.lo = N3.frac (1548115704791) (2199023255552) := rfl
  have hBridge76 : q11EdgeS002G033082P01.l.hi = N3.frac (1548115704793) (2199023255552) := rfl
  have hBridge77 : q11EdgeS002G033082P01.a.lo = N3.frac (202383750241) (137438953472) := rfl
  have hBridge78 : q11EdgeS002G033082P01.a.hi = N3.frac (809535000965) (549755813888) := rfl
  have hBridge79 : (q11EdgeS002G033082PE.getD 1 dflt).g.lo = q11EdgeS002G033082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS002G033082PE.getD 1 dflt).g.lo = N3.frac (-333700013469) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS002G033082PE.getD 1 dflt).g.hi = q11EdgeS002G033082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS002G033082PE.getD 1 dflt).g.hi = N3.frac (-166850006733) (549755813888) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS002G033082PE.getD 1 dflt).l.lo = q11EdgeS002G033082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS002G033082PE.getD 1 dflt).l.lo = N3.frac (1548115704791) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS002G033082PE.getD 1 dflt).l.hi = q11EdgeS002G033082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS002G033082PE.getD 1 dflt).l.hi = N3.frac (1548115704793) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS002G033082PE.getD 1 dflt).a.lo = q11EdgeS002G033082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS002G033082PE.getD 1 dflt).a.lo = N3.frac (202383750241) (137438953472) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS002G033082PE.getD 1 dflt).a.hi = q11EdgeS002G033082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS002G033082PE.getD 1 dflt).a.hi = N3.frac (809535000965) (549755813888) := hBridge89.trans hBridge78
  have hInt91 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt92 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-6809224471875 : Int) * (1548115704793 : Int) * (67620015324661666948317184 : Int) = (-10541467342370508831196875 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge95 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) = N3.frac (-10541467342370508831196875) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-6809224471875 : Int) * (1548115704791 : Int) * (67620015324661666948317184 : Int) = (-10541467342356890382253125 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge100 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) = N3.frac (-10541467342356890382253125) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (13207034243097981825843200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (108363992997713 : Int) * (202383750241 : Int) * (13207034243097981825843200 : Int) = (21931111293966620676198833 : Int) * 96093821361850 * 137438953472 := rfl
  have hBridge105 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo) = N3.frac (21931111293966620676198833) (13207034243097981825843200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (10565627394478385460674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (108363992997713 : Int) * (809535000965 : Int) * (10565627394478385460674560 : Int) = (17544889035194969339558609 : Int) * 96093821361850 * 549755813888 := rfl
  have hBridge110 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi) = N3.frac (17544889035194969339558609) (10565627394478385460674560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt112 : (13207034243097981825843200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : ((-10541467342370508831196875 : Int) * 13207034243097981825843200 + (21931111293966620676198833 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2543645562068464725773528749 : Int) * 67620015324661666948317184 * 13207034243097981825843200 := rfl
  have hBridge115 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) = N3.frac (2543645562068464725773528749) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt117 : (10565627394478385460674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt118 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt119 : ((-10541467342356890382253125 : Int) * 10565627394478385460674560 + (17544889035194969339558609 : Int) * 67620015324661666948317184) * (338100076623308334741585920 : Int) = (508729112414454566954609863 : Int) * 67620015324661666948317184 * 10565627394478385460674560 := rfl
  have hBridge120 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) = N3.frac (508729112414454566954609863) (338100076623308334741585920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS002G033082P02.g.lo = N3.frac (-426140580569) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G033082P02.g.hi = N3.frac (-213070290283) (549755813888) := rfl
  have hBridge123 : q11EdgeS002G033082P02.l.lo = N3.frac (352130230559) (549755813888) := rfl
  have hBridge124 : q11EdgeS002G033082P02.l.hi = N3.frac (704260461119) (1099511627776) := rfl
  have hBridge125 : q11EdgeS002G033082P02.a.lo = N3.frac (805982051783) (549755813888) := rfl
  have hBridge126 : q11EdgeS002G033082P02.a.hi = N3.frac (100747756473) (68719476736) := rfl
  have hBridge127 : (q11EdgeS002G033082PE.getD 2 dflt).g.lo = q11EdgeS002G033082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS002G033082PE.getD 2 dflt).g.lo = N3.frac (-426140580569) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS002G033082PE.getD 2 dflt).g.hi = q11EdgeS002G033082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS002G033082PE.getD 2 dflt).g.hi = N3.frac (-213070290283) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS002G033082PE.getD 2 dflt).l.lo = q11EdgeS002G033082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS002G033082PE.getD 2 dflt).l.lo = N3.frac (352130230559) (549755813888) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS002G033082PE.getD 2 dflt).l.hi = q11EdgeS002G033082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS002G033082PE.getD 2 dflt).l.hi = N3.frac (704260461119) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS002G033082PE.getD 2 dflt).a.lo = q11EdgeS002G033082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS002G033082PE.getD 2 dflt).a.lo = N3.frac (805982051783) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS002G033082PE.getD 2 dflt).a.hi = q11EdgeS002G033082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS002G033082PE.getD 2 dflt).a.hi = N3.frac (100747756473) (68719476736) := hBridge137.trans hBridge126
  have hInt139 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt140 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt141 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt142 : (-6809224471875 : Int) * (704260461119 : Int) * (33810007662330833474158592 : Int) = (-4795467566425466746528125 : Int) * 30750022835792 * 1099511627776 := rfl
  have hBridge143 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) = N3.frac (-4795467566425466746528125) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt145 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt146 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt147 : (-6809224471875 : Int) * (352130230559 : Int) * (16905003831165416737079296 : Int) = (-2397733783209328761028125 : Int) * 30750022835792 * 549755813888 := rfl
  have hBridge148 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) = N3.frac (-2397733783209328761028125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt150 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt151 : (52828136972391927303372800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt152 : (108363992997713 : Int) * (805982051783 : Int) * (52828136972391927303372800 : Int) = (87339433415695368566572279 : Int) * 96093821361850 * 549755813888 := rfl
  have hBridge153 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo) = N3.frac (87339433415695368566572279) (52828136972391927303372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt155 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt156 : (507962855503768531763200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt157 : (108363992997713 : Int) * (100747756473 : Int) * (507962855503768531763200 : Int) = (839802244382728197688173 : Int) * 96093821361850 * 68719476736 := rfl
  have hBridge158 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi) = N3.frac (839802244382728197688173) (507962855503768531763200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt160 : (52828136972391927303372800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt161 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt162 : ((-4795467566425466746528125 : Int) * 52828136972391927303372800 + (87339433415695368566572279 : Int) * 33810007662330833474158592) * (845250191558270836853964800 : Int) = (1277544245490489228401953339 : Int) * 33810007662330833474158592 * 52828136972391927303372800 := rfl
  have hBridge163 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) = N3.frac (1277544245490489228401953339) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt165 : (507962855503768531763200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt166 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt167 : ((-2397733783209328761028125 : Int) * 507962855503768531763200 + (839802244382728197688173 : Int) * 16905003831165416737079296) * (422625095779135418426982400 : Int) = (638772122746196641450856811 : Int) * 16905003831165416737079296 * 507962855503768531763200 := rfl
  have hBridge168 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) = N3.frac (638772122746196641450856811) (422625095779135418426982400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS002G033082P03.g.lo = N3.frac (-254785208665) (549755813888) := rfl
  have hBridge170 : q11EdgeS002G033082P03.g.hi = N3.frac (-509570417323) (1099511627776) := rfl
  have hBridge171 : q11EdgeS002G033082P03.l.lo = N3.frac (1259572396577) (2199023255552) := rfl
  have hBridge172 : q11EdgeS002G033082P03.l.hi = N3.frac (157446549573) (274877906944) := rfl
  have hBridge173 : q11EdgeS002G033082P03.a.lo = N3.frac (801930927645) (549755813888) := rfl
  have hBridge174 : q11EdgeS002G033082P03.a.hi = N3.frac (400965463823) (274877906944) := rfl
  have hBridge175 : (q11EdgeS002G033082PE.getD 3 dflt).g.lo = q11EdgeS002G033082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS002G033082PE.getD 3 dflt).g.lo = N3.frac (-254785208665) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS002G033082PE.getD 3 dflt).g.hi = q11EdgeS002G033082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS002G033082PE.getD 3 dflt).g.hi = N3.frac (-509570417323) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS002G033082PE.getD 3 dflt).l.lo = q11EdgeS002G033082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS002G033082PE.getD 3 dflt).l.lo = N3.frac (1259572396577) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS002G033082PE.getD 3 dflt).l.hi = q11EdgeS002G033082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS002G033082PE.getD 3 dflt).l.hi = N3.frac (157446549573) (274877906944) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS002G033082PE.getD 3 dflt).a.lo = q11EdgeS002G033082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS002G033082PE.getD 3 dflt).a.lo = N3.frac (801930927645) (549755813888) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS002G033082PE.getD 3 dflt).a.hi = q11EdgeS002G033082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS002G033082PE.getD 3 dflt).a.hi = N3.frac (400965463823) (274877906944) := hBridge185.trans hBridge174
  have hInt187 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt188 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt189 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt190 : (-6809224471875 : Int) * (157446549573 : Int) * (8452501915582708368539648 : Int) = (-1072088898364751931759375 : Int) * 30750022835792 * 274877906944 := rfl
  have hBridge191 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) = N3.frac (-1072088898364751931759375) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt193 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt194 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt195 : (-6809224471875 : Int) * (1259572396577 : Int) * (67620015324661666948317184 : Int) = (-8576711186870350882771875 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge196 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) = N3.frac (-8576711186870350882771875) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt198 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt199 : (10565627394478385460674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt200 : (108363992997713 : Int) * (801930927645 : Int) * (10565627394478385460674560 : Int) = (17380087485594454090695177 : Int) * 96093821361850 * 549755813888 := rfl
  have hBridge201 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo) = N3.frac (17380087485594454090695177) (10565627394478385460674560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt203 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt204 : (26414068486195963651686400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt205 : (108363992997713 : Int) * (400965463823 : Int) * (26414068486195963651686400 : Int) = (43450218714040317223236799 : Int) * 96093821361850 * 274877906944 := rfl
  have hBridge206 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi) = N3.frac (43450218714040317223236799) (26414068486195963651686400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt208 : (10565627394478385460674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt209 : (42262509577913541842698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt210 : ((-1072088898364751931759375 : Int) * 10565627394478385460674560 + (17380087485594454090695177 : Int) * 8452501915582708368539648) * (42262509577913541842698240 : Int) = (64159905450554056703983833 : Int) * 8452501915582708368539648 * 10565627394478385460674560 := rfl
  have hBridge211 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) = N3.frac (64159905450554056703983833) (42262509577913541842698240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt213 : (26414068486195963651686400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt214 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt215 : ((-8576711186870350882771875 : Int) * 26414068486195963651686400 + (43450218714040317223236799 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2566396218026821530217858261 : Int) * 67620015324661666948317184 * 26414068486195963651686400 := rfl
  have hBridge216 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) = N3.frac (2566396218026821530217858261) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS002G033082P04.g.lo = N3.frac (-583364858787) (1099511627776) := rfl
  have hBridge218 : q11EdgeS002G033082P04.g.hi = N3.frac (-583364857149) (1099511627776) := rfl
  have hBridge219 : q11EdgeS002G033082P04.l.lo = N3.frac (137493122627) (274877906944) := rfl
  have hBridge220 : q11EdgeS002G033082P04.l.hi = N3.frac (137493122877) (274877906944) := rfl
  have hBridge221 : q11EdgeS002G033082P04.a.lo = N3.frac (797269501545) (549755813888) := rfl
  have hBridge222 : q11EdgeS002G033082P04.a.hi = N3.frac (398634750773) (274877906944) := rfl
  have hBridge223 : (q11EdgeS002G033082PE.getD 4 dflt).g.lo = q11EdgeS002G033082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS002G033082PE.getD 4 dflt).g.lo = N3.frac (-583364858787) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS002G033082PE.getD 4 dflt).g.hi = q11EdgeS002G033082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS002G033082PE.getD 4 dflt).g.hi = N3.frac (-583364857149) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS002G033082PE.getD 4 dflt).l.lo = q11EdgeS002G033082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS002G033082PE.getD 4 dflt).l.lo = N3.frac (137493122627) (274877906944) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS002G033082PE.getD 4 dflt).l.hi = q11EdgeS002G033082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS002G033082PE.getD 4 dflt).l.hi = N3.frac (137493122877) (274877906944) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS002G033082PE.getD 4 dflt).a.lo = q11EdgeS002G033082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS002G033082PE.getD 4 dflt).a.lo = N3.frac (797269501545) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS002G033082PE.getD 4 dflt).a.hi = q11EdgeS002G033082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS002G033082PE.getD 4 dflt).a.hi = N3.frac (398634750773) (274877906944) := hBridge233.trans hBridge222
  have hInt235 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt236 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt237 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt238 : (-6809224471875 : Int) * (137493122877 : Int) * (8452501915582708368539648 : Int) = (-936221537008584805584375 : Int) * 30750022835792 * 274877906944 := rfl
  have hBridge239 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) = N3.frac (-936221537008584805584375) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt241 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt242 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt243 : (-6809224471875 : Int) * (137493122627 : Int) * (8452501915582708368539648 : Int) = (-936221535306278687615625 : Int) * 30750022835792 * 274877906944 := rfl
  have hBridge244 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) = N3.frac (-936221535306278687615625) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt246 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt247 : (10565627394478385460674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt248 : (108363992997713 : Int) * (797269501545 : Int) * (10565627394478385460674560 : Int) = (17279061336542502766993317 : Int) * 96093821361850 * 549755813888 := rfl
  have hBridge249 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo) = N3.frac (17279061336542502766993317) (10565627394478385460674560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt251 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt252 : (26414068486195963651686400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt253 : (108363992997713 : Int) * (398634750773 : Int) * (26414068486195963651686400 : Int) = (43197653341410438913982149 : Int) * 96093821361850 * 274877906944 := rfl
  have hBridge254 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi) = N3.frac (43197653341410438913982149) (26414068486195963651686400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt256 : (10565627394478385460674560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt257 : (42262509577913541842698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt258 : ((-936221537008584805584375 : Int) * 10565627394478385460674560 + (17279061336542502766993317 : Int) * 8452501915582708368539648) * (42262509577913541842698240 : Int) = (64435137661127087040051393 : Int) * 8452501915582708368539648 * 10565627394478385460674560 := rfl
  have hBridge259 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) = N3.frac (64435137661127087040051393) (42262509577913541842698240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt261 : (26414068486195963651686400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt262 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt263 : ((-936221535306278687615625 : Int) * 26414068486195963651686400 + (43197653341410438913982149 : Int) * 8452501915582708368539648) * (211312547889567709213491200 : Int) = (322175688348626544121466567 : Int) * 8452501915582708368539648 * 26414068486195963651686400 := rfl
  have hBridge264 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) = N3.frac (322175688348626544121466567) (211312547889567709213491200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS002G033082P05.g.lo = N3.frac (-80850939885) (137438953472) := rfl
  have hBridge266 : q11EdgeS002G033082P05.g.hi = N3.frac (-646807519077) (1099511627776) := rfl
  have hBridge267 : q11EdgeS002G033082P05.l.lo = N3.frac (232003909023) (549755813888) := rfl
  have hBridge268 : q11EdgeS002G033082P05.l.hi = N3.frac (464007818047) (1099511627776) := rfl
  have hBridge269 : q11EdgeS002G033082P05.a.lo = N3.frac (1583698955483) (1099511627776) := rfl
  have hBridge270 : q11EdgeS002G033082P05.a.hi = N3.frac (791849477743) (549755813888) := rfl
  have hBridge271 : (q11EdgeS002G033082PE.getD 5 dflt).g.lo = q11EdgeS002G033082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS002G033082PE.getD 5 dflt).g.lo = N3.frac (-80850939885) (137438953472) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS002G033082PE.getD 5 dflt).g.hi = q11EdgeS002G033082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS002G033082PE.getD 5 dflt).g.hi = N3.frac (-646807519077) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS002G033082PE.getD 5 dflt).l.lo = q11EdgeS002G033082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS002G033082PE.getD 5 dflt).l.lo = N3.frac (232003909023) (549755813888) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS002G033082PE.getD 5 dflt).l.hi = q11EdgeS002G033082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS002G033082PE.getD 5 dflt).l.hi = N3.frac (464007818047) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS002G033082PE.getD 5 dflt).a.lo = q11EdgeS002G033082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS002G033082PE.getD 5 dflt).a.lo = N3.frac (1583698955483) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS002G033082PE.getD 5 dflt).a.hi = q11EdgeS002G033082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS002G033082PE.getD 5 dflt).a.hi = N3.frac (791849477743) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt284 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt285 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt286 : (-6809224471875 : Int) * (464007818047 : Int) * (33810007662330833474158592 : Int) = (-3159533389786954668928125 : Int) * 30750022835792 * 1099511627776 := rfl
  have hBridge287 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) = N3.frac (-3159533389786954668928125) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt289 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt290 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt291 : (-6809224471875 : Int) * (232003909023 : Int) * (16905003831165416737079296 : Int) = (-1579766694890072722228125 : Int) * 30750022835792 * 549755813888 := rfl
  have hBridge292 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) = N3.frac (-1579766694890072722228125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt294 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt295 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt296 : (108363992997713 : Int) * (1583698955483 : Int) * (105656273944783854606745600 : Int) = (171615942522445204107810379 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge297 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo) = N3.frac (171615942522445204107810379) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt299 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt300 : (52828136972391927303372800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt301 : (108363992997713 : Int) * (791849477743 : Int) * (52828136972391927303372800 : Int) = (85807971261385148043401759 : Int) * 96093821361850 * 549755813888 := rfl
  have hBridge302 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi) = N3.frac (85807971261385148043401759) (52828136972391927303372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt304 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt305 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt306 : ((-3159533389786954668928125 : Int) * 105656273944783854606745600 + (171615942522445204107810379 : Int) * 33810007662330833474158592) * (845250191558270836853964800 : Int) = (1293939205434887766139279907 : Int) * 33810007662330833474158592 * 105656273944783854606745600 := rfl
  have hBridge307 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) = N3.frac (1293939205434887766139279907) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt309 : (52828136972391927303372800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt310 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt311 : ((-1579766694890072722228125 : Int) * 52828136972391927303372800 + (85807971261385148043401759 : Int) * 16905003831165416737079296) * (422625095779135418426982400 : Int) = (646969602718829366291510947 : Int) * 16905003831165416737079296 * 52828136972391927303372800 := rfl
  have hBridge312 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) = N3.frac (646969602718829366291510947) (422625095779135418426982400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS002G033082P06.g.lo = N3.frac (-699068897357) (1099511627776) := rfl
  have hBridge314 : q11EdgeS002G033082P06.g.hi = N3.frac (-349534448677) (549755813888) := rfl
  have hBridge315 : q11EdgeS002G033082P06.l.lo = N3.frac (23180283141) (68719476736) := rfl
  have hBridge316 : q11EdgeS002G033082P06.l.hi = N3.frac (370884530257) (1099511627776) := rfl
  have hBridge317 : q11EdgeS002G033082P06.a.lo = N3.frac (1570941278869) (1099511627776) := rfl
  have hBridge318 : q11EdgeS002G033082P06.a.hi = N3.frac (1570941278871) (1099511627776) := rfl
  have hBridge319 : (q11EdgeS002G033082PE.getD 6 dflt).g.lo = q11EdgeS002G033082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS002G033082PE.getD 6 dflt).g.lo = N3.frac (-699068897357) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS002G033082PE.getD 6 dflt).g.hi = q11EdgeS002G033082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS002G033082PE.getD 6 dflt).g.hi = N3.frac (-349534448677) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS002G033082PE.getD 6 dflt).l.lo = q11EdgeS002G033082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS002G033082PE.getD 6 dflt).l.lo = N3.frac (23180283141) (68719476736) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS002G033082PE.getD 6 dflt).l.hi = q11EdgeS002G033082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS002G033082PE.getD 6 dflt).l.hi = N3.frac (370884530257) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS002G033082PE.getD 6 dflt).a.lo = q11EdgeS002G033082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS002G033082PE.getD 6 dflt).a.lo = N3.frac (1570941278869) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS002G033082PE.getD 6 dflt).a.hi = q11EdgeS002G033082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS002G033082PE.getD 6 dflt).a.hi = N3.frac (1570941278871) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt332 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt333 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt334 : (-6809224471875 : Int) * (370884530257 : Int) * (33810007662330833474158592 : Int) = (-2525436019665828283021875 : Int) * 30750022835792 * 1099511627776 := rfl
  have hBridge335 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) = N3.frac (-2525436019665828283021875) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt337 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt338 : (2113125478895677092134912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt339 : (-6809224471875 : Int) * (23180283141 : Int) * (2113125478895677092134912 : Int) = (-157839751228688691159375 : Int) * 30750022835792 * 68719476736 := rfl
  have hBridge340 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) = N3.frac (-157839751228688691159375) (2113125478895677092134912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt342 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt343 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt344 : (108363992997713 : Int) * (1570941278869 : Int) * (105656273944783854606745600 : Int) = (170233469743178621212226597 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge345 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo) = N3.frac (170233469743178621212226597) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt347 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt348 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt349 : (108363992997713 : Int) * (1570941278871 : Int) * (105656273944783854606745600 : Int) = (170233469743395349198222023 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge350 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi) = N3.frac (170233469743395349198222023) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt352 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt353 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt354 : ((-2525436019665828283021875 : Int) * 105656273944783854606745600 + (170233469743178621212226597 : Int) * 33810007662330833474158592) * (845250191558270836853964800 : Int) = (1298731857453783262622265901 : Int) * 33810007662330833474158592 * 105656273944783854606745600 := rfl
  have hBridge355 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) = N3.frac (1298731857453783262622265901) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (2113125478895677092134912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt357 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt358 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt359 : ((-157839751228688691159375 : Int) * 105656273944783854606745600 + (170233469743395349198222023 : Int) * 2113125478895677092134912) * (105656273944783854606745600 : Int) = (162341482181960914640253273 : Int) * 2113125478895677092134912 * 105656273944783854606745600 := rfl
  have hBridge360 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) = N3.frac (162341482181960914640253273) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS002G033082P07.g.lo = N3.frac (-92397240781) (137438953472) := rfl
  have hBridge362 : q11EdgeS002G033082P07.g.hi = N3.frac (-739177926245) (1099511627776) := rfl
  have hBridge363 : q11EdgeS002G033082P07.l.lo = N3.frac (67333005785) (274877906944) := rfl
  have hBridge364 : q11EdgeS002G033082P07.l.hi = N3.frac (538664046283) (2199023255552) := rfl
  have hBridge365 : q11EdgeS002G033082P07.a.lo = N3.frac (1555712312189) (1099511627776) := rfl
  have hBridge366 : q11EdgeS002G033082P07.a.hi = N3.frac (1555712312191) (1099511627776) := rfl
  have hBridge367 : (q11EdgeS002G033082PE.getD 7 dflt).g.lo = q11EdgeS002G033082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS002G033082PE.getD 7 dflt).g.lo = N3.frac (-92397240781) (137438953472) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS002G033082PE.getD 7 dflt).g.hi = q11EdgeS002G033082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS002G033082PE.getD 7 dflt).g.hi = N3.frac (-739177926245) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS002G033082PE.getD 7 dflt).l.lo = q11EdgeS002G033082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS002G033082PE.getD 7 dflt).l.lo = N3.frac (67333005785) (274877906944) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS002G033082PE.getD 7 dflt).l.hi = q11EdgeS002G033082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS002G033082PE.getD 7 dflt).l.hi = N3.frac (538664046283) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS002G033082PE.getD 7 dflt).a.lo = q11EdgeS002G033082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS002G033082PE.getD 7 dflt).a.lo = N3.frac (1555712312189) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS002G033082PE.getD 7 dflt).a.hi = q11EdgeS002G033082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS002G033082PE.getD 7 dflt).a.hi = N3.frac (1555712312191) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt380 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt381 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt382 : (-6809224471875 : Int) * (538664046283 : Int) * (67620015324661666948317184 : Int) = (-3667884406069411231790625 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge383 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) = N3.frac (-3667884406069411231790625) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt385 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt386 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt387 : (-6809224471875 : Int) * (67333005785 : Int) * (8452501915582708368539648 : Int) = (-458485550756122944796875 : Int) * 30750022835792 * 274877906944 := rfl
  have hBridge388 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) = N3.frac (-458485550756122944796875) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt390 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt391 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt392 : (108363992997713 : Int) * (1555712312189 : Int) * (105656273944783854606745600 : Int) = (168583198104504696619023757 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge393 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo) = N3.frac (168583198104504696619023757) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt395 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt396 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt397 : (108363992997713 : Int) * (1555712312191 : Int) * (105656273944783854606745600 : Int) = (168583198104721424605019183 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge398 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi) = N3.frac (168583198104721424605019183) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt400 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt401 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt402 : ((-3667884406069411231790625 : Int) * 105656273944783854606745600 + (168583198104504696619023757 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2605634059520339865109614487 : Int) * 67620015324661666948317184 * 105656273944783854606745600 := rfl
  have hBridge403 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) = N3.frac (2605634059520339865109614487) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt405 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt406 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt407 : ((-458485550756122944796875 : Int) * 105656273944783854606745600 + (168583198104721424605019183 : Int) * 8452501915582708368539648) * (211312547889567709213491200 : Int) = (325704257440539775590116491 : Int) * 8452501915582708368539648 * 105656273944783854606745600 := rfl
  have hBridge408 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) = N3.frac (325704257440539775590116491) (211312547889567709213491200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS002G033082P08.g.lo = N3.frac (-765983446093) (1099511627776) := rfl
  have hBridge410 : q11EdgeS002G033082P08.g.hi = N3.frac (-765983446065) (1099511627776) := rfl
  have hBridge411 : q11EdgeS002G033082P08.l.lo = N3.frac (315440152929) (2199023255552) := rfl
  have hBridge412 : q11EdgeS002G033082P08.l.hi = N3.frac (19715009561) (137438953472) := rfl
  have hBridge413 : q11EdgeS002G033082P08.a.lo = N3.frac (1537224967923) (1099511627776) := rfl
  have hBridge414 : q11EdgeS002G033082P08.a.hi = N3.frac (1537224967925) (1099511627776) := rfl
  have hBridge415 : (q11EdgeS002G033082PE.getD 8 dflt).g.lo = q11EdgeS002G033082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS002G033082PE.getD 8 dflt).g.lo = N3.frac (-765983446093) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS002G033082PE.getD 8 dflt).g.hi = q11EdgeS002G033082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS002G033082PE.getD 8 dflt).g.hi = N3.frac (-765983446065) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS002G033082PE.getD 8 dflt).l.lo = q11EdgeS002G033082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS002G033082PE.getD 8 dflt).l.lo = N3.frac (315440152929) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS002G033082PE.getD 8 dflt).l.hi = q11EdgeS002G033082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS002G033082PE.getD 8 dflt).l.hi = N3.frac (19715009561) (137438953472) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS002G033082PE.getD 8 dflt).a.lo = q11EdgeS002G033082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS002G033082PE.getD 8 dflt).a.lo = N3.frac (1537224967923) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS002G033082PE.getD 8 dflt).a.hi = q11EdgeS002G033082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS002G033082PE.getD 8 dflt).a.hi = N3.frac (1537224967925) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt428 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt429 : (325096227522411860328448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt430 : (-6809224471875 : Int) * (19715009561 : Int) * (325096227522411860328448 : Int) = (-10326455812770061584375 : Int) * 30750022835792 * 137438953472 := rfl
  have hBridge431 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) = N3.frac (-10326455812770061584375) (325096227522411860328448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt433 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt434 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt435 : (-6809224471875 : Int) * (315440152929 : Int) * (67620015324661666948317184 : Int) = (-2147902808736139259371875 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge436 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) = N3.frac (-2147902808736139259371875) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt438 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt439 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt440 : (108363992997713 : Int) * (1537224967923 : Int) * (105656273944783854606745600 : Int) = (166579835659917563037360099 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge441 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo) = N3.frac (166579835659917563037360099) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt443 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt444 : (4226250957791354184269824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt445 : (108363992997713 : Int) * (1537224967925 : Int) * (4226250957791354184269824 : Int) = (6663193426405371640934221 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge446 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi) = N3.frac (6663193426405371640934221) (4226250957791354184269824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (325096227522411860328448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt448 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt449 : (6603517121548990912921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt450 : ((-10326455812770061584375 : Int) * 105656273944783854606745600 + (166579835659917563037360099 : Int) * 325096227522411860328448) * (6603517121548990912921600 : Int) = (10201483595047955813902389 : Int) * 325096227522411860328448 * 105656273944783854606745600 := rfl
  have hBridge451 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo)) = N3.frac (10201483595047955813902389) (6603517121548990912921600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt453 : (4226250957791354184269824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt454 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt455 : ((-2147902808736139259371875 : Int) * 4226250957791354184269824 + (6663193426405371640934221 : Int) * 67620015324661666948317184) * (67620015324661666948317184 : Int) = (104463192013749806995575661 : Int) * 67620015324661666948317184 * 4226250957791354184269824 := rfl
  have hBridge456 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi)) = N3.frac (104463192013749806995575661) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS002G033082F00.g.lo = N3.frac (526316389185) (1099511627776) := rfl
  have hBridge458 : q11EdgeS002G033082F00.g.hi = N3.frac (526316389189) (1099511627776) := rfl
  have hBridge459 : q11EdgeS002G033082F00.l.lo = N3.frac (2336677742253) (2199023255552) := rfl
  have hBridge460 : q11EdgeS002G033082F00.l.hi = N3.frac (2336677742255) (2199023255552) := rfl
  have hBridge461 : q11EdgeS002G033082F00.a.lo = N3.frac (825844554427) (549755813888) := rfl
  have hBridge462 : q11EdgeS002G033082F00.a.hi = N3.frac (206461138607) (137438953472) := rfl
  have hBridge463 : (q11EdgeS002G033082FE.getD 0 dflt).g.lo = q11EdgeS002G033082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS002G033082FE.getD 0 dflt).g.lo = N3.frac (526316389185) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS002G033082FE.getD 0 dflt).g.hi = q11EdgeS002G033082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS002G033082FE.getD 0 dflt).g.hi = N3.frac (526316389189) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS002G033082FE.getD 0 dflt).l.lo = q11EdgeS002G033082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS002G033082FE.getD 0 dflt).l.lo = N3.frac (2336677742253) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS002G033082FE.getD 0 dflt).l.hi = q11EdgeS002G033082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS002G033082FE.getD 0 dflt).l.hi = N3.frac (2336677742255) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS002G033082FE.getD 0 dflt).a.lo = q11EdgeS002G033082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS002G033082FE.getD 0 dflt).a.lo = N3.frac (825844554427) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS002G033082FE.getD 0 dflt).a.hi = q11EdgeS002G033082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS002G033082FE.getD 0 dflt).a.hi = N3.frac (206461138607) (137438953472) := hBridge473.trans hBridge462
  have hInt475 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt476 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt477 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt478 : (-6809224471875 : Int) * (2336677742255 : Int) * (67620015324661666948317184 : Int) = (-15910963265448369746578125 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge479 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) = N3.frac (-15910963265448369746578125) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt481 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt482 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt483 : (-6809224471875 : Int) * (2336677742253 : Int) * (67620015324661666948317184 : Int) = (-15910963265434751297634375 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge484 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) = N3.frac (-15910963265434751297634375) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt486 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt487 : (52828136972391927303372800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt488 : (108363992997713 : Int) * (825844554427 : Int) * (52828136972391927303372800 : Int) = (89491813513126840515025451 : Int) * 96093821361850 * 549755813888 := rfl
  have hBridge489 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo) = N3.frac (89491813513126840515025451) (52828136972391927303372800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt491 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt492 : (13207034243097981825843200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt493 : (108363992997713 : Int) * (206461138607 : Int) * (13207034243097981825843200 : Int) = (22372953378308801127005791 : Int) * 96093821361850 * 137438953472 := rfl
  have hBridge494 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi) = N3.frac (22372953378308801127005791) (13207034243097981825843200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt496 : (52828136972391927303372800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt497 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt498 : ((-15910963265448369746578125 : Int) * 52828136972391927303372800 + (89491813513126840515025451 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2465963950783849652816361307 : Int) * 67620015324661666948317184 * 52828136972391927303372800 := rfl
  have hBridge499 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) = N3.frac (2465963950783849652816361307) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt501 : (13207034243097981825843200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt502 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt503 : ((-15910963265434751297634375 : Int) * 13207034243097981825843200 + (22372953378308801127005791 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2465963950787657761815881873 : Int) * 67620015324661666948317184 * 13207034243097981825843200 := rfl
  have hBridge504 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) = N3.frac (2465963950787657761815881873) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS002G033082F01.g.lo = N3.frac (1865587763471) (1099511627776) := rfl
  have hBridge506 : q11EdgeS002G033082F01.g.hi = N3.frac (466396940869) (274877906944) := rfl
  have hBridge507 : q11EdgeS002G033082F01.l.lo = N3.frac (1494188961513) (1099511627776) := rfl
  have hBridge508 : q11EdgeS002G033082F01.l.hi = N3.frac (747094480757) (549755813888) := rfl
  have hBridge509 : q11EdgeS002G033082F01.a.lo = N3.frac (1671052402269) (1099511627776) := rfl
  have hBridge510 : q11EdgeS002G033082F01.a.hi = N3.frac (1671052402271) (1099511627776) := rfl
  have hBridge511 : (q11EdgeS002G033082FE.getD 1 dflt).g.lo = q11EdgeS002G033082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS002G033082FE.getD 1 dflt).g.lo = N3.frac (1865587763471) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS002G033082FE.getD 1 dflt).g.hi = q11EdgeS002G033082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS002G033082FE.getD 1 dflt).g.hi = N3.frac (466396940869) (274877906944) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS002G033082FE.getD 1 dflt).l.lo = q11EdgeS002G033082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS002G033082FE.getD 1 dflt).l.lo = N3.frac (1494188961513) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS002G033082FE.getD 1 dflt).l.hi = q11EdgeS002G033082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS002G033082FE.getD 1 dflt).l.hi = N3.frac (747094480757) (549755813888) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS002G033082FE.getD 1 dflt).a.lo = q11EdgeS002G033082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS002G033082FE.getD 1 dflt).a.lo = N3.frac (1671052402269) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS002G033082FE.getD 1 dflt).a.hi = q11EdgeS002G033082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS002G033082FE.getD 1 dflt).a.hi = N3.frac (1671052402271) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt524 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt525 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt526 : (-6809224471875 : Int) * (747094480757 : Int) * (16905003831165416737079296 : Int) = (-5087134021173310675209375 : Int) * 30750022835792 * 549755813888 := rfl
  have hBridge527 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) = N3.frac (-5087134021173310675209375) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt529 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt530 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt531 : (-6809224471875 : Int) * (1494188961513 : Int) * (33810007662330833474158592 : Int) = (-10174268042339812125946875 : Int) * 30750022835792 * 1099511627776 := rfl
  have hBridge532 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) = N3.frac (-10174268042339812125946875) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt534 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt535 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt536 : (108363992997713 : Int) * (1671052402269 : Int) * (105656273944783854606745600 : Int) = (181081910818289403273010797 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge537 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo) = N3.frac (181081910818289403273010797) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt539 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt540 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt541 : (108363992997713 : Int) * (1671052402271 : Int) * (105656273944783854606745600 : Int) = (181081910818506131259006223 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge542 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi) = N3.frac (181081910818506131259006223) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt544 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt545 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt546 : ((-5087134021173310675209375 : Int) * 105656273944783854606745600 + (181081910818289403273010797 : Int) * 16905003831165416737079296) * (422625095779135418426982400 : Int) = (597149292743824846211808813 : Int) * 16905003831165416737079296 * 105656273944783854606745600 := rfl
  have hBridge547 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) = N3.frac (597149292743824846211808813) (422625095779135418426982400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt549 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt550 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt551 : ((-10174268042339812125946875 : Int) * 105656273944783854606745600 + (181081910818506131259006223 : Int) * 33810007662330833474158592) * (845250191558270836853964800 : Int) = (1194298585489553746923377909 : Int) * 33810007662330833474158592 * 105656273944783854606745600 := rfl
  have hBridge552 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) = N3.frac (1194298585489553746923377909) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS002G033082F02.g.lo = N3.frac (3490142089605) (1099511627776) := rfl
  have hBridge554 : q11EdgeS002G033082F02.g.hi = N3.frac (3490142089743) (1099511627776) := rfl
  have hBridge555 : q11EdgeS002G033082F02.l.lo = N3.frac (3490766324503) (2199023255552) := rfl
  have hBridge556 : q11EdgeS002G033082F02.l.hi = N3.frac (3490766324559) (2199023255552) := rfl
  have hBridge557 : q11EdgeS002G033082F02.a.lo = N3.frac (1682508554053) (1099511627776) := rfl
  have hBridge558 : q11EdgeS002G033082F02.a.hi = N3.frac (1682508554055) (1099511627776) := rfl
  have hBridge559 : (q11EdgeS002G033082FE.getD 2 dflt).g.lo = q11EdgeS002G033082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS002G033082FE.getD 2 dflt).g.lo = N3.frac (3490142089605) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS002G033082FE.getD 2 dflt).g.hi = q11EdgeS002G033082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS002G033082FE.getD 2 dflt).g.hi = N3.frac (3490142089743) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS002G033082FE.getD 2 dflt).l.lo = q11EdgeS002G033082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS002G033082FE.getD 2 dflt).l.lo = N3.frac (3490766324503) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS002G033082FE.getD 2 dflt).l.hi = q11EdgeS002G033082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS002G033082FE.getD 2 dflt).l.hi = N3.frac (3490766324559) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS002G033082FE.getD 2 dflt).a.lo = q11EdgeS002G033082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS002G033082FE.getD 2 dflt).a.lo = N3.frac (1682508554053) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS002G033082FE.getD 2 dflt).a.hi = q11EdgeS002G033082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS002G033082FE.getD 2 dflt).a.hi = N3.frac (1682508554055) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt572 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt573 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt574 : (-6809224471875 : Int) * (3490766324559 : Int) * (67620015324661666948317184 : Int) = (-23769411482784291617278125 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge575 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) = N3.frac (-23769411482784291617278125) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt577 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt578 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt579 : (-6809224471875 : Int) * (3490766324503 : Int) * (67620015324661666948317184 : Int) = (-23769411482402975046853125 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge580 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) = N3.frac (-23769411482402975046853125) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt582 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt583 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt584 : (108363992997713 : Int) * (1682508554053 : Int) * (105656273944783854606745600 : Int) = (182323345169991516565880789 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge585 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo) = N3.frac (182323345169991516565880789) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt587 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt588 : (21131254788956770921349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt589 : (108363992997713 : Int) * (1682508554055 : Int) * (21131254788956770921349120 : Int) = (36464669034041648910375243 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge590 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi) = N3.frac (36464669034041648910375243) (21131254788956770921349120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt592 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt593 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt594 : ((-23769411482784291617278125 : Int) * 105656273944783854606745600 + (182323345169991516565880789 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2322938235650256974622139499 : Int) * 67620015324661666948317184 * 105656273944783854606745600 := rfl
  have hBridge595 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) = N3.frac (2322938235650256974622139499) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt597 : (21131254788956770921349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt598 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt599 : ((-23769411482402975046853125 : Int) * 21131254788956770921349120 + (36464669034041648910375243 : Int) * 67620015324661666948317184) * (338100076623308334741585920 : Int) = (464587647132651507331738263 : Int) * 67620015324661666948317184 * 21131254788956770921349120 := rfl
  have hBridge600 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) = N3.frac (464587647132651507331738263) (338100076623308334741585920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS002G033082F03.g.lo = N3.frac (2670445412417) (549755813888) := rfl
  have hBridge602 : q11EdgeS002G033082F03.g.hi = N3.frac (2670445412421) (549755813888) := rfl
  have hBridge603 : q11EdgeS002G033082F03.l.lo = N3.frac (1949792982845) (1099511627776) := rfl
  have hBridge604 : q11EdgeS002G033082F03.l.hi = N3.frac (974896491423) (549755813888) := rfl
  have hBridge605 : q11EdgeS002G033082F03.a.lo = N3.frac (1690078207009) (1099511627776) := rfl
  have hBridge606 : q11EdgeS002G033082F03.a.hi = N3.frac (1690078207011) (1099511627776) := rfl
  have hBridge607 : (q11EdgeS002G033082FE.getD 3 dflt).g.lo = q11EdgeS002G033082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS002G033082FE.getD 3 dflt).g.lo = N3.frac (2670445412417) (549755813888) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS002G033082FE.getD 3 dflt).g.hi = q11EdgeS002G033082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS002G033082FE.getD 3 dflt).g.hi = N3.frac (2670445412421) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS002G033082FE.getD 3 dflt).l.lo = q11EdgeS002G033082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS002G033082FE.getD 3 dflt).l.lo = N3.frac (1949792982845) (1099511627776) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS002G033082FE.getD 3 dflt).l.hi = q11EdgeS002G033082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS002G033082FE.getD 3 dflt).l.hi = N3.frac (974896491423) (549755813888) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS002G033082FE.getD 3 dflt).a.lo = q11EdgeS002G033082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS002G033082FE.getD 3 dflt).a.lo = N3.frac (1690078207009) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS002G033082FE.getD 3 dflt).a.hi = q11EdgeS002G033082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS002G033082FE.getD 3 dflt).a.hi = N3.frac (1690078207011) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt620 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt621 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt622 : (-6809224471875 : Int) * (974896491423 : Int) * (16905003831165416737079296 : Int) = (-6638289046942567642228125 : Int) * 30750022835792 * 549755813888 := rfl
  have hBridge623 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) = N3.frac (-6638289046942567642228125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt625 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt626 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt627 : (-6809224471875 : Int) * (1949792982845 : Int) * (33810007662330833474158592 : Int) = (-13276578093878326059984375 : Int) * 30750022835792 * 1099511627776 := rfl
  have hBridge628 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) = N3.frac (-13276578093878326059984375) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt630 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt631 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt632 : (108363992997713 : Int) * (1690078207009 : Int) * (105656273944783854606745600 : Int) = (183143622989910618077570417 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge633 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo) = N3.frac (183143622989910618077570417) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt635 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt636 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt637 : (108363992997713 : Int) * (1690078207011 : Int) * (105656273944783854606745600 : Int) = (183143622990127346063565843 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge638 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi) = N3.frac (183143622990127346063565843) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt640 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt641 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt642 : ((-6638289046942567642228125 : Int) * 105656273944783854606745600 + (183143622989910618077570417 : Int) * 16905003831165416737079296) * (422625095779135418426982400 : Int) = (566617265786078281254578543 : Int) * 16905003831165416737079296 * 105656273944783854606745600 := rfl
  have hBridge643 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)) = N3.frac (566617265786078281254578543) (422625095779135418426982400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt645 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt646 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt647 : ((-13276578093878326059984375 : Int) * 105656273944783854606745600 + (183143622990127346063565843 : Int) * 33810007662330833474158592) * (845250191558270836853964800 : Int) = (1133234531574060617008917369 : Int) * 33810007662330833474158592 * 105656273944783854606745600 := rfl
  have hBridge648 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)) = N3.frac (1133234531574060617008917369) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS002G033082F04.g.lo = N3.frac (922387158495) (137438953472) := rfl
  have hBridge650 : q11EdgeS002G033082F04.g.hi = N3.frac (3689548634115) (549755813888) := rfl
  have hBridge651 : q11EdgeS002G033082F04.l.lo = N3.frac (2122124398653) (1099511627776) := rfl
  have hBridge652 : q11EdgeS002G033082F04.l.hi = N3.frac (530531099673) (274877906944) := rfl
  have hBridge653 : q11EdgeS002G033082F04.a.lo = N3.frac (1695451812757) (1099511627776) := rfl
  have hBridge654 : q11EdgeS002G033082F04.a.hi = N3.frac (1695451812759) (1099511627776) := rfl
  have hBridge655 : (q11EdgeS002G033082FE.getD 4 dflt).g.lo = q11EdgeS002G033082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS002G033082FE.getD 4 dflt).g.lo = N3.frac (922387158495) (137438953472) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS002G033082FE.getD 4 dflt).g.hi = q11EdgeS002G033082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS002G033082FE.getD 4 dflt).g.hi = N3.frac (3689548634115) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS002G033082FE.getD 4 dflt).l.lo = q11EdgeS002G033082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS002G033082FE.getD 4 dflt).l.lo = N3.frac (2122124398653) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS002G033082FE.getD 4 dflt).l.hi = q11EdgeS002G033082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS002G033082FE.getD 4 dflt).l.hi = N3.frac (530531099673) (274877906944) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS002G033082FE.getD 4 dflt).a.lo = q11EdgeS002G033082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS002G033082FE.getD 4 dflt).a.lo = N3.frac (1695451812757) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS002G033082FE.getD 4 dflt).a.hi = q11EdgeS002G033082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS002G033082FE.getD 4 dflt).a.hi = N3.frac (1695451812759) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt668 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt669 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt670 : (-6809224471875 : Int) * (530531099673 : Int) * (8452501915582708368539648 : Int) = (-3612505346984146410196875 : Int) * 30750022835792 * 274877906944 := rfl
  have hBridge671 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.hi) = N3.frac (-3612505346984146410196875) (8452501915582708368539648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt673 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt674 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt675 : (-6809224471875 : Int) * (2122124398653 : Int) * (33810007662330833474158592 : Int) = (-14450021387671025886384375 : Int) * 30750022835792 * 1099511627776 := rfl
  have hBridge676 : (q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.lo) = N3.frac (-14450021387671025886384375) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt678 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt679 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt680 : (108363992997713 : Int) * (1695451812757 : Int) * (105656273944783854606745600 : Int) = (183725928365559360405224741 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge681 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.lo) = N3.frac (183725928365559360405224741) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt683 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt684 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt685 : (108363992997713 : Int) * (1695451812759 : Int) * (105656273944783854606745600 : Int) = (183725928365776088391220167 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge686 : (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.hi) = N3.frac (183725928365776088391220167) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (8452501915582708368539648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt688 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt689 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt690 : ((-3612505346984146410196875 : Int) * 105656273944783854606745600 + (183725928365559360405224741 : Int) * 8452501915582708368539648) * (211312547889567709213491200 : Int) = (277139223056515060555527607 : Int) * 8452501915582708368539648 * 105656273944783854606745600 := rfl
  have hBridge691 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.lo)) = N3.frac (277139223056515060555527607) (211312547889567709213491200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt693 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt694 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt695 : ((-14450021387671025886384375 : Int) * 105656273944783854606745600 + (183725928365776088391220167 : Int) * 33810007662330833474158592) * (845250191558270836853964800 : Int) = (1108556892234433059970151961 : Int) * 33810007662330833474158592 * 105656273944783854606745600 := rfl
  have hBridge696 : ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.hi)) = N3.frac (1108556892234433059970151961) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS002G033082E0.g.lo = N3.frac (-234509003) (34359738368) := rfl
  have hBridge698 : q11EdgeS002G033082E0.g.hi = N3.frac (-3752143869) (549755813888) := rfl
  have hBridge699 : q11EdgeS002G033082E0.l.lo = N3.frac (960432988605) (1099511627776) := rfl
  have hBridge700 : q11EdgeS002G033082E0.l.hi = N3.frac (1920865977509) (2199023255552) := rfl
  have hBridge701 : q11EdgeS002G033082E0.a.lo = N3.frac (1635957646817) (1099511627776) := rfl
  have hBridge702 : q11EdgeS002G033082E0.a.hi = N3.frac (1635957646819) (1099511627776) := rfl
  have hInt703 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt704 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt705 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt706 : (-6809224471875 : Int) * (1920865977509 : Int) * (67620015324661666948317184 : Int) = (-13079607621246376153059375 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge707 : (q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) = N3.frac (-13079607621246376153059375) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt709 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt710 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt711 : (-6809224471875 : Int) * (960432988605 : Int) * (33810007662330833474158592 : Int) = (-6539803809605209017984375 : Int) * 30750022835792 * 1099511627776 := rfl
  have hBridge712 : (q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) = N3.frac (-6539803809605209017984375) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt714 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt715 : (8127405688060296508211200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt716 : (108363992997713 : Int) * (1635957646817 : Int) * (8127405688060296508211200 : Int) = (13636838691094801934056117 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge717 : (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo) = N3.frac (13636838691094801934056117) (8127405688060296508211200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt719 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt720 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt721 : (108363992997713 : Int) * (1635957646819 : Int) * (105656273944783854606745600 : Int) = (177278902984449153128724947 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge722 : (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi) = N3.frac (177278902984449153128724947) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt724 : (8127405688060296508211200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt725 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt726 : ((-13079607621246376153059375 : Int) * 8127405688060296508211200 + (13636838691094801934056117 : Int) * 67620015324661666948317184) * (1690500383116541673707929600 : Int) = (2509472257216559398457187961 : Int) * 67620015324661666948317184 * 8127405688060296508211200 := rfl
  have hBridge727 : ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)) = N3.frac (2509472257216559398457187961) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt729 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt730 : (65019245504482372065689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt731 : ((-6539803809605209017984375 : Int) * 105656273944783854606745600 + (177278902984449153128724947 : Int) * 33810007662330833474158592) * (65019245504482372065689600 : Int) = (96518163741189461506168477 : Int) * 33810007662330833474158592 * 105656273944783854606745600 := rfl
  have hBridge732 : ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)) = N3.frac (96518163741189461506168477) (65019245504482372065689600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS002G033082E2.g.lo = N3.frac (-540629206517) (1099511627776) := rfl
  have hBridge734 : q11EdgeS002G033082E2.g.hi = N3.frac (-270314603255) (549755813888) := rfl
  have hBridge735 : q11EdgeS002G033082E2.l.lo = N3.frac (-915409702351) (1099511627776) := rfl
  have hBridge736 : q11EdgeS002G033082E2.l.hi = N3.frac (-1830819404669) (2199023255552) := rfl
  have hBridge737 : q11EdgeS002G033082E2.a.lo = N3.frac (1206447789285) (1099511627776) := rfl
  have hBridge738 : q11EdgeS002G033082E2.a.hi = N3.frac (1206447789287) (1099511627776) := rfl
  have hInt739 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt740 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt741 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt742 : (-6809224471875 : Int) * (-1830819404669 : Int) * (67620015324661666948317184 : Int) = (12466460293855773434184375 : Int) * 30750022835792 * 2199023255552 := rfl
  have hBridge743 : (q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) = N3.frac (12466460293855773434184375) (67620015324661666948317184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt745 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt746 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt747 : (-6809224471875 : Int) * (-915409702351 : Int) * (33810007662330833474158592 : Int) = (6233230147040238920878125 : Int) * 30750022835792 * 1099511627776 := rfl
  have hBridge748 : (q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) = N3.frac (6233230147040238920878125) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt750 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt751 : (21131254788956770921349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt752 : (108363992997713 : Int) * (1206447789285 : Int) * (21131254788956770921349120 : Int) = (26147099958037213782181041 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge753 : (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo) = N3.frac (26147099958037213782181041) (21131254788956770921349120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (96093821361850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt755 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt756 : (8127405688060296508211200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt757 : (108363992997713 : Int) * (1206447789287 : Int) * (8127405688060296508211200 : Int) = (10056576906954061299761587 : Int) * 96093821361850 * 1099511627776 := rfl
  have hBridge758 : (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi) = N3.frac (10056576906954061299761587) (8127405688060296508211200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt760 : (21131254788956770921349120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt761 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt762 : ((12466460293855773434184375 : Int) * 21131254788956770921349120 + (26147099958037213782181041 : Int) * 67620015324661666948317184) * (338100076623308334741585920 : Int) = (480685900797874287685818531 : Int) * 67620015324661666948317184 * 21131254788956770921349120 := rfl
  have hBridge763 : ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo)) = N3.frac (480685900797874287685818531) (338100076623308334741585920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt765 : (8127405688060296508211200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt766 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt767 : ((6233230147040238920878125 : Int) * 8127405688060296508211200 + (10056576906954061299761587 : Int) * 33810007662330833474158592) * (845250191558270836853964800 : Int) = (1201714751999228348197158173 : Int) * 33810007662330833474158592 * 8127405688060296508211200 := rfl
  have hBridge768 : ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi)) = N3.frac (1201714751999228348197158173) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
  have hBridge769 : (3000000000000 : Rat) = N3.frac (3000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3000000000000 : Int)
  have hBridge770 : (denominator : Rat) = (3000000000000 : Rat) := by simp only [denominator, Nat.cast_ofNat]
  have hBridge771 : (denominator : Rat) = N3.frac (3000000000000) (1) := hBridge770.trans hBridge769
  have hInt772 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt773 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt774 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt775 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt776 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge777 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge4).trans (N3.div hInt772 hInt775 hInt773 hInt774 hInt776)
  have hBridge778 : (28 : Rat) = N3.frac (28) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (28 : Int)
  have hBridge779 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = (28 : Rat) := by rfl
  have hBridge780 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (28) (1) := hBridge779.trans hBridge778
  have hInt781 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt782 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt783 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt784 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt785 : (28 : Int) * 1 * (750000000000 : Int) = (7 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge786 : (((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (7) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge780 hBridge771).trans (N3.div hInt781 hInt784 hInt782 hInt783 hInt785)
  have hInt787 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt788 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt789 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt790 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt791 : (7 : Int) * 8 * (93750000000 : Int) = (7 : Int) * 750000000000 * (1 : Int) := rfl
  have hBridge792 : ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (7) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge786 hBridge777).trans (N3.div hInt787 hInt790 hInt788 hInt789 hInt791)
  have hBridge793 : (q11RhoPQ 0) = ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge794 : (q11RhoPQ 0) = N3.frac (7) (93750000000) := hBridge793.trans hBridge792
  have hInt795 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt796 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt797 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt798 : ((2532180324628835522284639661 : Int) * 338100076623308334741585920 - (508729112414454566954609863 : Int) * 1690500383116541673707929600) * (845250191558270836853964800 : Int) = (-5732618721718656244204827 : Int) * 1690500383116541673707929600 * 338100076623308334741585920 := rfl
  have hBridge799 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))) = N3.frac (-5732618721718656244204827) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt801 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt802 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt803 : ((2532180324632643631284160227 : Int) * 1690500383116541673707929600 - (2543645562068464725773528749 : Int) * 1690500383116541673707929600) * (845250191558270836853964800 : Int) = (-5732618717910547244684261 : Int) * 1690500383116541673707929600 * 1690500383116541673707929600 := rfl
  have hBridge804 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))) = N3.frac (-5732618717910547244684261) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt806 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7 rfl
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt810 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt811 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt812 : (7 : Int) * (-5732618721718656244204827 : Int) * (26414068486195963651686400000000000000 : Int) = (-13376110350676864569811263 : Int) * 93750000000 * 845250191558270836853964800 := rfl
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)))) = N3.frac (-13376110350676864569811263) (26414068486195963651686400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt815 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt816 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt817 : (7 : Int) * (-5732618717910547244684261 : Int) * (79242205458587890955059200000000000000 : Int) = (-40128331025373830712789827 : Int) * 93750000000 * 845250191558270836853964800 := rfl
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)))) = N3.frac (-40128331025373830712789827) (79242205458587890955059200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt820 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt821 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt822 : ((0 : Int) * 26414068486195963651686400000000000000 + (-13376110350676864569811263 : Int) * 1) * (26414068486195963651686400000000000000 : Int) = (-13376110350676864569811263 : Int) * 1 * 26414068486195963651686400000000000000 := rfl
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) = N3.frac (-13376110350676864569811263) (26414068486195963651686400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt825 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt826 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt827 : ((0 : Int) * 79242205458587890955059200000000000000 + (-40128331025373830712789827 : Int) * 1) * (79242205458587890955059200000000000000 : Int) = (-40128331025373830712789827 : Int) * 1 * 79242205458587890955059200000000000000 := rfl
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) = N3.frac (-40128331025373830712789827) (79242205458587890955059200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
  have hBridge829 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge830 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge831 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge830.trans hBridge829
  have hInt832 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt833 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt834 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt835 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt836 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge837 : (((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge831 hBridge771).trans (N3.div hInt832 hInt835 hInt833 hInt834 hInt836)
  have hInt838 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt839 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt840 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt841 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt842 : (0 : Int) * 8 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := rfl
  have hBridge843 : ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge837 hBridge777).trans (N3.div hInt838 hInt841 hInt839 hInt840 hInt842)
  have hBridge844 : (q11RhoPQ 1) = ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge845 : (q11RhoPQ 1) = N3.frac (0) (1) := hBridge844.trans hBridge843
  have hInt846 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt847 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt848 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt849 : ((2543645562068464725773528749 : Int) * 422625095779135418426982400 - (638772122746196641450856811 : Int) * 1690500383116541673707929600) * (338100076623308334741585920 : Int) = (-2288585783264368005979699 : Int) * 1690500383116541673707929600 * 422625095779135418426982400 := rfl
  have hBridge850 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))) = N3.frac (-2288585783264368005979699) (338100076623308334741585920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt852 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt853 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt854 : ((508729112414454566954609863 : Int) * 845250191558270836853964800 - (1277544245490489228401953339 : Int) * 338100076623308334741585920) * (1690500383116541673707929600 : Int) = (-11442928908705622030857363 : Int) * 338100076623308334741585920 * 845250191558270836853964800 := rfl
  have hBridge855 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))) = N3.frac (-11442928908705622030857363) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt857 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt861 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt862 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt863 : (0 : Int) * (-2288585783264368005979699 : Int) * (1 : Int) = (0 : Int) * 1 * 338100076623308334741585920 := rfl
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt866 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt867 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt868 : (0 : Int) * (-11442928908705622030857363 : Int) * (1 : Int) = (0 : Int) * 1 * 1690500383116541673707929600 := rfl
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt871 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt872 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt873 : ((-13376110350676864569811263 : Int) * 1 + (0 : Int) * 26414068486195963651686400000000000000) * (26414068486195963651686400000000000000 : Int) = (-13376110350676864569811263 : Int) * 26414068486195963651686400000000000000 * 1 := rfl
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) = N3.frac (-13376110350676864569811263) (26414068486195963651686400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt876 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt877 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt878 : ((-40128331025373830712789827 : Int) * 1 + (0 : Int) * 79242205458587890955059200000000000000) * (79242205458587890955059200000000000000 : Int) = (-40128331025373830712789827 : Int) * 79242205458587890955059200000000000000 * 1 := rfl
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) = N3.frac (-40128331025373830712789827) (79242205458587890955059200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
  have hBridge880 : (107702656325 : Rat) = N3.frac (107702656325) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (107702656325 : Int)
  have hBridge881 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = (107702656325 : Rat) := by rfl
  have hBridge882 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (107702656325) (1) := hBridge881.trans hBridge880
  have hInt883 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt884 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt885 : (120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt886 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt887 : (107702656325 : Int) * 1 * (120000000000 : Int) = (4308106253 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge888 : (((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (4308106253) (120000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge882 hBridge771).trans (N3.div hInt883 hInt886 hInt884 hInt885 hInt887)
  have hInt889 : (120000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt890 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt891 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt892 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt893 : (4308106253 : Int) * 8 * (15000000000 : Int) = (4308106253 : Int) * 120000000000 * (1 : Int) := rfl
  have hBridge894 : ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (4308106253) (15000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge888 hBridge777).trans (N3.div hInt889 hInt892 hInt890 hInt891 hInt893)
  have hBridge895 : (q11RhoPQ 2) = ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge896 : (q11RhoPQ 2) = N3.frac (4308106253) (15000000000) := hBridge895.trans hBridge894
  have hInt897 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt898 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt899 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt900 : ((1277544245490489228401953339 : Int) * 1690500383116541673707929600 - (2566396218026821530217858261 : Int) * 845250191558270836853964800) * (1690500383116541673707929600 : Int) = (-11307727045843073413951583 : Int) * 845250191558270836853964800 * 1690500383116541673707929600 := rfl
  have hBridge901 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))) = N3.frac (-11307727045843073413951583) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt903 : (42262509577913541842698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt904 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt905 : ((638772122746196641450856811 : Int) * 42262509577913541842698240 - (64159905450554056703983833 : Int) * 422625095779135418426982400) * (422625095779135418426982400 : Int) = (-2826931759343925588981519 : Int) * 422625095779135418426982400 * 42262509577913541842698240 := rfl
  have hBridge906 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))) = N3.frac (-2826931759343925588981519) (422625095779135418426982400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt908 : 0 < (15000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14999999999 rfl
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308106253 rfl
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt912 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt913 : (25357505746748125105618944000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt914 : (4308106253 : Int) * (-11307727045843073413951583 : Int) * (25357505746748125105618944000000000000 : Int) = (-48714889593413762231382872161548499 : Int) * 15000000000 * 1690500383116541673707929600 := rfl
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)))) = N3.frac (-48714889593413762231382872161548499) (25357505746748125105618944000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt917 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt918 : (2113125478895677092134912000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt919 : (4308106253 : Int) * (-2826931759343925588981519 : Int) * (2113125478895677092134912000000000000 : Int) = (-4059574129744619002485996635112769 : Int) * 15000000000 * 422625095779135418426982400 := rfl
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)))) = N3.frac (-4059574129744619002485996635112769) (2113125478895677092134912000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt922 : (25357505746748125105618944000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt923 : (48764434128361779049267200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt924 : ((-13376110350676864569811263 : Int) * 25357505746748125105618944000000000000 + (-48714889593413762231382872161548499 : Int) * 26414068486195963651686400000000000000) * (48764434128361779049267200000000000000 : Int) = (-93682480012028515707755119516475599 : Int) * 26414068486195963651686400000000000000 * 25357505746748125105618944000000000000 := rfl
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) = N3.frac (-93682480012028515707755119516475599) (48764434128361779049267200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt927 : (2113125478895677092134912000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt928 : (158484410917175781910118400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt929 : ((-40128331025373830712789827 : Int) * 2113125478895677092134912000000000000 + (-4059574129744619002485996635112769 : Int) * 79242205458587890955059200000000000000) * (158484410917175781910118400000000000000 : Int) = (-304468059811103087237197409059037329 : Int) * 79242205458587890955059200000000000000 * 2113125478895677092134912000000000000 := rfl
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) = N3.frac (-304468059811103087237197409059037329) (158484410917175781910118400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
  have hBridge931 : (206939134529 : Rat) = N3.frac (206939134529) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (206939134529 : Int)
  have hBridge932 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = (206939134529 : Rat) := by rfl
  have hBridge933 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (206939134529) (1) := hBridge932.trans hBridge931
  have hInt934 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt935 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt936 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt937 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt938 : (206939134529 : Int) * 1 * (3000000000000 : Int) = (206939134529 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge939 : (((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (206939134529) (3000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge933 hBridge771).trans (N3.div hInt934 hInt937 hInt935 hInt936 hInt938)
  have hInt940 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt941 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt942 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt943 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt944 : (206939134529 : Int) * 8 * (375000000000 : Int) = (206939134529 : Int) * 3000000000000 * (1 : Int) := rfl
  have hBridge945 : ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (206939134529) (375000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge939 hBridge777).trans (N3.div hInt940 hInt943 hInt941 hInt942 hInt944)
  have hBridge946 : (q11RhoPQ 3) = ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge947 : (q11RhoPQ 3) = N3.frac (206939134529) (375000000000) := hBridge946.trans hBridge945
  have hInt948 : (42262509577913541842698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt949 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt950 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt951 : ((64159905450554056703983833 : Int) * 211312547889567709213491200 - (322175688348626544121466567 : Int) * 42262509577913541842698240) * (105656273944783854606745600 : Int) = (-688080547928130300773701 : Int) * 42262509577913541842698240 * 211312547889567709213491200 := rfl
  have hBridge952 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))) = N3.frac (-688080547928130300773701) (105656273944783854606745600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt954 : (42262509577913541842698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt955 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt956 : ((2566396218026821530217858261 : Int) * 42262509577913541842698240 - (64435137661127087040051393 : Int) * 1690500383116541673707929600) * (1690500383116541673707929600 : Int) = (-11009288418261951384197459 : Int) * 1690500383116541673707929600 * 42262509577913541842698240 := rfl
  have hBridge957 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))) = N3.frac (-11009288418261951384197459) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt959 : 0 < (375000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374999999999 rfl
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206939134529 rfl
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt963 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt964 : (39621102729293945477529600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt965 : (206939134529 : Int) * (-688080547928130300773701 : Int) * (39621102729293945477529600000000000000 : Int) = (-142390793074487388535250144024221829 : Int) * 375000000000 * 105656273944783854606745600 := rfl
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)))) = N3.frac (-142390793074487388535250144024221829) (39621102729293945477529600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt968 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt969 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt970 : (206939134529 : Int) * (-11009288418261951384197459 : Int) * (633937643668703127640473600000000000000 : Int) = (-2278252617055271577856495732700961811 : Int) * 375000000000 * 1690500383116541673707929600 := rfl
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)))) = N3.frac (-2278252617055271577856495732700961811) (633937643668703127640473600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (48764434128361779049267200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt973 : (39621102729293945477529600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt974 : (211312547889567709213491200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt975 : ((-93682480012028515707755119516475599 : Int) * 39621102729293945477529600000000000000 + (-142390793074487388535250144024221829 : Int) * 48764434128361779049267200000000000000) * (211312547889567709213491200000000000000 : Int) = (-1165374976449389640254939619367244017 : Int) * 48764434128361779049267200000000000000 * 39621102729293945477529600000000000000 := rfl
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) = N3.frac (-1165374976449389640254939619367244017) (211312547889567709213491200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (158484410917175781910118400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt978 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt979 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt980 : ((-304468059811103087237197409059037329 : Int) * 633937643668703127640473600000000000000 + (-2278252617055271577856495732700961811 : Int) * 158484410917175781910118400000000000000) * (633937643668703127640473600000000000000 : Int) = (-3496124856299683926805285368937111127 : Int) * 158484410917175781910118400000000000000 * 633937643668703127640473600000000000000 := rfl
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) = N3.frac (-3496124856299683926805285368937111127) (633937643668703127640473600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
  have hBridge982 : (260854191850 : Rat) = N3.frac (260854191850) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (260854191850 : Int)
  have hBridge983 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = (260854191850 : Rat) := by rfl
  have hBridge984 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = N3.frac (260854191850) (1) := hBridge983.trans hBridge982
  have hInt985 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt986 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt987 : (60000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt988 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt989 : (260854191850 : Int) * 1 * (60000000000 : Int) = (5217083837 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge990 : (((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (5217083837) (60000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge984 hBridge771).trans (N3.div hInt985 hInt988 hInt986 hInt987 hInt989)
  have hInt991 : (60000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt992 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt993 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt994 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt995 : (5217083837 : Int) * 8 * (7500000000 : Int) = (5217083837 : Int) * 60000000000 * (1 : Int) := rfl
  have hBridge996 : ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (5217083837) (7500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge990 hBridge777).trans (N3.div hInt991 hInt994 hInt992 hInt993 hInt995)
  have hBridge997 : (q11RhoPQ 4) = ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge998 : (q11RhoPQ 4) = N3.frac (5217083837) (7500000000) := hBridge997.trans hBridge996
  have hInt999 : (42262509577913541842698240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1000 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1001 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1002 : ((64435137661127087040051393 : Int) * 422625095779135418426982400 - (646969602718829366291510947 : Int) * 42262509577913541842698240) * (422625095779135418426982400 : Int) = (-2618226107558495890997017 : Int) * 42262509577913541842698240 * 422625095779135418426982400 := rfl
  have hBridge1003 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))) = N3.frac (-2618226107558495890997017) (422625095779135418426982400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1005 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1006 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1007 : ((322175688348626544121466567 : Int) * 845250191558270836853964800 - (1293939205434887766139279907 : Int) * 211312547889567709213491200) * (845250191558270836853964800 : Int) = (-5236452040381589653413639 : Int) * 211312547889567709213491200 * 845250191558270836853964800 := rfl
  have hBridge1008 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))) = N3.frac (-5236452040381589653413639) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1010 : 0 < (7500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7499999999 rfl
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5217083837 rfl
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1014 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1015 : (3169688218343515638202368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1016 : (5217083837 : Int) * (-2618226107558495890997017 : Int) * (3169688218343515638202368000000000000 : Int) = (-13659505107354852444951451205914229 : Int) * 7500000000 * 422625095779135418426982400 := rfl
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)))) = N3.frac (-13659505107354852444951451205914229) (3169688218343515638202368000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1019 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1020 : (2113125478895677092134912000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1021 : (5217083837 : Int) * (-5236452040381589653413639 : Int) * (2113125478895677092134912000000000000 : Int) = (-9106336434366820897730242634084281 : Int) * 7500000000 * 845250191558270836853964800 := rfl
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)))) = N3.frac (-9106336434366820897730242634084281) (2113125478895677092134912000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (211312547889567709213491200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1024 : (3169688218343515638202368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1025 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1026 : ((-1165374976449389640254939619367244017 : Int) * 3169688218343515638202368000000000000 + (-13659505107354852444951451205914229 : Int) * 211312547889567709213491200000000000000) * (633937643668703127640473600000000000000 : Int) = (-6228025950819139409755109099284577851 : Int) * 211312547889567709213491200000000000000 * 3169688218343515638202368000000000000 := rfl
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) = N3.frac (-6228025950819139409755109099284577851) (633937643668703127640473600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1029 : (2113125478895677092134912000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1030 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1031 : ((-3496124856299683926805285368937111127 : Int) * 2113125478895677092134912000000000000 + (-9106336434366820897730242634084281 : Int) * 633937643668703127640473600000000000000) * (633937643668703127640473600000000000000 : Int) = (-6228025786609730196124358159162395427 : Int) * 633937643668703127640473600000000000000 * 2113125478895677092134912000000000000 := rfl
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) = N3.frac (-6228025786609730196124358159162395427) (633937643668703127640473600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
  have hBridge1033 : (321658806124 : Rat) = N3.frac (321658806124) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (321658806124 : Int)
  have hBridge1034 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = (321658806124 : Rat) := by rfl
  have hBridge1035 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = N3.frac (321658806124) (1) := hBridge1034.trans hBridge1033
  have hInt1036 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1037 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1038 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1039 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1040 : (321658806124 : Int) * 1 * (750000000000 : Int) = (80414701531 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge1041 : (((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (80414701531) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1035 hBridge771).trans (N3.div hInt1036 hInt1039 hInt1037 hInt1038 hInt1040)
  have hInt1042 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1043 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1044 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1045 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1046 : (80414701531 : Int) * 8 * (93750000000 : Int) = (80414701531 : Int) * 750000000000 * (1 : Int) := rfl
  have hBridge1047 : ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (80414701531) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1041 hBridge777).trans (N3.div hInt1042 hInt1045 hInt1043 hInt1044 hInt1046)
  have hBridge1048 : (q11RhoPQ 5) = ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1049 : (q11RhoPQ 5) = N3.frac (80414701531) (93750000000) := hBridge1048.trans hBridge1047
  have hInt1050 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1051 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1052 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1053 : ((1293939205434887766139279907 : Int) * 105656273944783854606745600 - (162341482181960914640253273 : Int) * 845250191558270836853964800) * (845250191558270836853964800 : Int) = (-4792652020799550982746277 : Int) * 845250191558270836853964800 * 105656273944783854606745600 := rfl
  have hBridge1054 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))) = N3.frac (-4792652020799550982746277) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1056 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1057 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1058 : ((646969602718829366291510947 : Int) * 845250191558270836853964800 - (1298731857453783262622265901 : Int) * 422625095779135418426982400) * (845250191558270836853964800 : Int) = (-4792652016124530039244007 : Int) * 422625095779135418426982400 * 845250191558270836853964800 := rfl
  have hBridge1059 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))) = N3.frac (-4792652016124530039244007) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1061 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80414701531 rfl
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1065 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1066 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1067 : (80414701531 : Int) * (-4792652020799550982746277 : Int) * (79242205458587890955059200000000000000 : Int) = (-385399681794539896256359595656450087 : Int) * 93750000000 * 845250191558270836853964800 := rfl
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)))) = N3.frac (-385399681794539896256359595656450087) (79242205458587890955059200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1070 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1071 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1072 : (80414701531 : Int) * (-4792652016124530039244007 : Int) * (79242205458587890955059200000000000000 : Int) = (-385399681418599482433450539785474717 : Int) * 93750000000 * 845250191558270836853964800 := rfl
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)))) = N3.frac (-385399681418599482433450539785474717) (79242205458587890955059200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1075 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1076 : (211312547889567709213491200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1077 : ((-6228025950819139409755109099284577851 : Int) * 79242205458587890955059200000000000000 + (-385399681794539896256359595656450087 : Int) * 633937643668703127640473600000000000000) * (211312547889567709213491200000000000000 : Int) = (-3103741135058486193268661954845392849 : Int) * 633937643668703127640473600000000000000 * 79242205458587890955059200000000000000 := rfl
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))))) = N3.frac (-3103741135058486193268661954845392849) (211312547889567709213491200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1080 : (79242205458587890955059200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1081 : (16254811376120593016422400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1082 : ((-6228025786609730196124358159162395427 : Int) * 79242205458587890955059200000000000000 + (-385399681418599482433450539785474717 : Int) * 633937643668703127640473600000000000000) * (16254811376120593016422400000000000000 : Int) = (-238749313793808360399793909678107517 : Int) * 633937643668703127640473600000000000000 * 79242205458587890955059200000000000000 := rfl
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))))) = N3.frac (-238749313793808360399793909678107517) (16254811376120593016422400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
  have hBridge1084 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1085 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1086 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1085.trans hBridge1084
  have hInt1087 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1088 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1089 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1090 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1091 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge1092 : (((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1086 hBridge771).trans (N3.div hInt1087 hInt1090 hInt1088 hInt1089 hInt1091)
  have hInt1093 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1094 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1095 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1096 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1097 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := rfl
  have hBridge1098 : ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1092 hBridge777).trans (N3.div hInt1093 hInt1096 hInt1094 hInt1095 hInt1097)
  have hBridge1099 : (q11RhoPQ 6) = ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1100 : (q11RhoPQ 6) = N3.frac (93749999999) (93750000000) := hBridge1099.trans hBridge1098
  have hInt1101 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1102 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1103 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1104 : ((1298731857453783262622265901 : Int) * 211312547889567709213491200 - (325704257440539775590116491 : Int) * 845250191558270836853964800) * (845250191558270836853964800 : Int) = (-4085172308375839738200063 : Int) * 845250191558270836853964800 * 211312547889567709213491200 := rfl
  have hBridge1105 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi))) = N3.frac (-4085172308375839738200063) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (105656273944783854606745600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1107 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1108 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1109 : ((162341482181960914640253273 : Int) * 1690500383116541673707929600 - (2605634059520339865109614487 : Int) * 105656273944783854606745600) * (1690500383116541673707929600 : Int) = (-8170344608965230865562119 : Int) * 105656273944783854606745600 * 1690500383116541673707929600 := rfl
  have hBridge1110 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo))) = N3.frac (-8170344608965230865562119) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1112 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1116 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1117 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1118 : (93749999999 : Int) * (-4085172308375839738200063 : Int) * (26414068486195963651686400000000000000 : Int) = (-127661634635383267715960022170599979 : Int) * 93750000000 * 845250191558270836853964800 := rfl
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)))) = N3.frac (-127661634635383267715960022170599979) (26414068486195963651686400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1121 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1122 : (158484410917175781910118400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1123 : (93749999999 : Int) * (-8170344608965230865562119 : Int) * (158484410917175781910118400000000000000 : Int) = (-765969807082320049037483425384437881 : Int) * 93750000000 * 1690500383116541673707929600 := rfl
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)))) = N3.frac (-765969807082320049037483425384437881) (158484410917175781910118400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (211312547889567709213491200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1126 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1127 : (211312547889567709213491200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1128 : ((-3103741135058486193268661954845392849 : Int) * 26414068486195963651686400000000000000 + (-127661634635383267715960022170599979 : Int) * 211312547889567709213491200000000000000) * (211312547889567709213491200000000000000 : Int) = (-4125034212141552334996342132210192681 : Int) * 211312547889567709213491200000000000000 * 26414068486195963651686400000000000000 := rfl
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi))))) = N3.frac (-4125034212141552334996342132210192681) (211312547889567709213491200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (16254811376120593016422400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1131 : (158484410917175781910118400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1132 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1133 : ((-238749313793808360399793909678107517 : Int) * 158484410917175781910118400000000000000 + (-765969807082320049037483425384437881 : Int) * 16254811376120593016422400000000000000) * (633937643668703127640473600000000000000 : Int) = (-12375102466287806251741896178983944687 : Int) * 16254811376120593016422400000000000000 * 158484410917175781910118400000000000000 := rfl
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo))))) = N3.frac (-12375102466287806251741896178983944687) (633937643668703127640473600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
  have hBridge1135 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1136 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1137 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1136.trans hBridge1135
  have hInt1138 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1139 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1140 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1141 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1142 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge1143 : (((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1137 hBridge771).trans (N3.div hInt1138 hInt1141 hInt1139 hInt1140 hInt1142)
  have hInt1144 : (750000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1145 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1146 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1147 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1148 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := rfl
  have hBridge1149 : ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1143 hBridge777).trans (N3.div hInt1144 hInt1147 hInt1145 hInt1146 hInt1148)
  have hBridge1150 : (q11RhoPQ 7) = ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1151 : (q11RhoPQ 7) = N3.frac (93749999999) (93750000000) := hBridge1150.trans hBridge1149
  have hInt1152 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1153 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1154 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1155 : ((2605634059520339865109614487 : Int) * 67620015324661666948317184 - (104463192013749806995575661 : Int) * 1690500383116541673707929600) * (845250191558270836853964800 : Int) = (-2972870411702654889888519 : Int) * 1690500383116541673707929600 * 67620015324661666948317184 := rfl
  have hBridge1156 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))) = N3.frac (-2972870411702654889888519) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1158 : (6603517121548990912921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1159 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1160 : ((325704257440539775590116491 : Int) * 6603517121548990912921600 - (10201483595047955813902389 : Int) * 211312547889567709213491200) * (211312547889567709213491200 : Int) = (-743217600994810454759957 : Int) * 211312547889567709213491200 * 6603517121548990912921600 := rfl
  have hBridge1161 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))) = N3.frac (-743217600994810454759957) (211312547889567709213491200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1163 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1167 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1168 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1169 : (93749999999 : Int) * (-2972870411702654889888519 : Int) * (26414068486195963651686400000000000000 : Int) = (-92902200364717008505115333786703827 : Int) * 93750000000 * 845250191558270836853964800 := rfl
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi)))) = N3.frac (-92902200364717008505115333786703827) (26414068486195963651686400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1172 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1173 : (19810551364646972738764800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1174 : (93749999999 : Int) * (-743217600994810454759957 : Int) * (19810551364646972738764800000000000000 : Int) = (-69676650092520262532751158295240043 : Int) * 93750000000 * 211312547889567709213491200 := rfl
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo)))) = N3.frac (-69676650092520262532751158295240043) (19810551364646972738764800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (211312547889567709213491200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1177 : (26414068486195963651686400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1178 : (211312547889567709213491200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1179 : ((-4125034212141552334996342132210192681 : Int) * 26414068486195963651686400000000000000 + (-92902200364717008505115333786703827 : Int) * 211312547889567709213491200000000000000) * (211312547889567709213491200000000000000 : Int) = (-4868251815059288403037264802503823297 : Int) * 211312547889567709213491200000000000000 * 26414068486195963651686400000000000000 := rfl
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))))) = N3.frac (-4868251815059288403037264802503823297) (211312547889567709213491200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1182 : (19810551364646972738764800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1183 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1184 : ((-12375102466287806251741896178983944687 : Int) * 19810551364646972738764800000000000000 + (-69676650092520262532751158295240043 : Int) * 633937643668703127640473600000000000000) * (633937643668703127640473600000000000000 : Int) = (-14604755269248454652789933244431626063 : Int) * 633937643668703127640473600000000000000 * 19810551364646972738764800000000000000 := rfl
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))))) = N3.frac (-14604755269248454652789933244431626063) (633937643668703127640473600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
  have hBridge1186 : (2334546252656 : Rat) = N3.frac (2334546252656) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2334546252656 : Int)
  have hBridge1187 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = (2334546252656 : Rat) := by rfl
  have hBridge1188 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (2334546252656) (1) := hBridge1187.trans hBridge1186
  have hInt1189 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1190 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1191 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1192 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1193 : (2334546252656 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge1194 : (((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1188 hBridge771).trans (N3.div hInt1189 hInt1192 hInt1190 hInt1191 hInt1193)
  have hInt1195 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1196 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1197 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1198 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1199 : (145909140791 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 187500000000 * (1 : Int) := rfl
  have hBridge1200 : ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1194 hBridge2).trans (N3.div hInt1195 hInt1198 hInt1196 hInt1197 hInt1199)
  have hBridge1201 : (q11RhoFQ 0) = ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1202 : (q11RhoFQ 0) = N3.frac (145909140791) (187500000000) := hBridge1201.trans hBridge1200
  have hInt1203 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1204 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1205 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1206 : ((597149292743824846211808813 : Int) * 1690500383116541673707929600 - (2465963950787657761815881873 : Int) * 422625095779135418426982400) * (1690500383116541673707929600 : Int) = (-77366779812358376968646621 : Int) * 422625095779135418426982400 * 1690500383116541673707929600 := rfl
  have hBridge1207 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi))) = N3.frac (-77366779812358376968646621) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1209 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1210 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1211 : ((1194298585489553746923377909 : Int) * 1690500383116541673707929600 - (2465963950783849652816361307 : Int) * 845250191558270836853964800) * (1690500383116541673707929600 : Int) = (-77366779804742158969605489 : Int) * 845250191558270836853964800 * 1690500383116541673707929600 := rfl
  have hBridge1212 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo))) = N3.frac (-77366779804742158969605489) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1214 : 0 < (187500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187499999999 rfl
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145909140791 rfl
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1218 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1219 : (316968821834351563820236800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1220 : (145909140791 : Int) * (-77366779812358376968646621 : Int) * (316968821834351563820236800000000000000 : Int) = (-11288520368187694986866511616215417211 : Int) * 187500000000 * 1690500383116541673707929600 := rfl
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)))) = N3.frac (-11288520368187694986866511616215417211) (316968821834351563820236800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1223 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1224 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1225 : (145909140791 : Int) * (-77366779804742158969605489 : Int) * (105656273944783854606745600000000000000 : Int) = (-3762840122358806387516490261409133933 : Int) * 187500000000 * 1690500383116541673707929600 := rfl
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)))) = N3.frac (-3762840122358806387516490261409133933) (105656273944783854606745600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1228 : (316968821834351563820236800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1229 : (316968821834351563820236800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1230 : ((0 : Int) * 316968821834351563820236800000000000000 + (-11288520368187694986866511616215417211 : Int) * 1) * (316968821834351563820236800000000000000 : Int) = (-11288520368187694986866511616215417211 : Int) * 1 * 316968821834351563820236800000000000000 := rfl
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi))))) = N3.frac (-11288520368187694986866511616215417211) (316968821834351563820236800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1233 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1234 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1235 : ((0 : Int) * 105656273944783854606745600000000000000 + (-3762840122358806387516490261409133933 : Int) * 1) * (105656273944783854606745600000000000000 : Int) = (-3762840122358806387516490261409133933 : Int) * 1 * 105656273944783854606745600000000000000 := rfl
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo))))) = N3.frac (-3762840122358806387516490261409133933) (105656273944783854606745600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
  have hBridge1237 : (652078675810 : Rat) = N3.frac (652078675810) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (652078675810 : Int)
  have hBridge1238 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = (652078675810 : Rat) := by rfl
  have hBridge1239 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (652078675810) (1) := hBridge1238.trans hBridge1237
  have hInt1240 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1241 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1242 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1243 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1244 : (652078675810 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge1245 : (((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1239 hBridge771).trans (N3.div hInt1240 hInt1243 hInt1241 hInt1242 hInt1244)
  have hInt1246 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1247 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1248 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1249 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1250 : (65207867581 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 300000000000 * (1 : Int) := rfl
  have hBridge1251 : ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1245 hBridge2).trans (N3.div hInt1246 hInt1249 hInt1247 hInt1248 hInt1250)
  have hBridge1252 : (q11RhoFQ 1) = ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1253 : (q11RhoFQ 1) = N3.frac (65207867581) (300000000000) := hBridge1252.trans hBridge1251
  have hInt1254 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1255 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1256 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1257 : ((2322938235650256974622139499 : Int) * 845250191558270836853964800 - (1194298585489553746923377909 : Int) * 1690500383116541673707929600) * (1690500383116541673707929600 : Int) = (-65658935328850519224616319 : Int) * 1690500383116541673707929600 * 845250191558270836853964800 := rfl
  have hBridge1258 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi))) = N3.frac (-65658935328850519224616319) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1260 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1261 : (130038491008964744131379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1262 : ((464587647132651507331738263 : Int) * 422625095779135418426982400 - (597149292743824846211808813 : Int) * 338100076623308334741585920) * (130038491008964744131379200 : Int) = (-5050687331695526783734149 : Int) * 338100076623308334741585920 * 422625095779135418426982400 := rfl
  have hBridge1263 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo))) = N3.frac (-5050687331695526783734149) (130038491008964744131379200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1265 : 0 < (300000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299999999999 rfl
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65207867581 rfl
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1269 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1270 : (507150114934962502112378880000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1271 : (65207867581 : Int) * (-65658935328850519224616319 : Int) * (507150114934962502112378880000000000000 : Int) = (-4281479160433127346541875724883654339 : Int) * 300000000000 * 1690500383116541673707929600 := rfl
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)))) = N3.frac (-4281479160433127346541875724883654339) (507150114934962502112378880000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1274 : (130038491008964744131379200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1275 : (13003849100896474413137920000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1276 : (65207867581 : Int) * (-5050687331695526783734149 : Int) * (13003849100896474413137920000000000000 : Int) = (-109781516906078711574591737566574523 : Int) * 300000000000 * 130038491008964744131379200 := rfl
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)))) = N3.frac (-109781516906078711574591737566574523) (13003849100896474413137920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (316968821834351563820236800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1279 : (507150114934962502112378880000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1280 : (845250191558270836853964800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1281 : ((-11288520368187694986866511616215417211 : Int) * 507150114934962502112378880000000000000 + (-4281479160433127346541875724883654339 : Int) * 316968821834351563820236800000000000000) * (845250191558270836853964800000000000000 : Int) = (-37238519582555732209213823851380536461 : Int) * 316968821834351563820236800000000000000 * 507150114934962502112378880000000000000 := rfl
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi))))) = N3.frac (-37238519582555732209213823851380536461) (845250191558270836853964800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1284 : (13003849100896474413137920000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1285 : (845250191558270836853964800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1286 : ((-3762840122358806387516490261409133933 : Int) * 13003849100896474413137920000000000000 + (-109781516906078711574591737566574523 : Int) * 105656273944783854606745600000000000000) * (845250191558270836853964800000000000000 : Int) = (-37238519577765567352480385033100415459 : Int) * 105656273944783854606745600000000000000 * 13003849100896474413137920000000000000 := rfl
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo))))) = N3.frac (-37238519577765567352480385033100415459) (845250191558270836853964800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
  have hBridge1288 : (13375071534 : Rat) = N3.frac (13375071534) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13375071534 : Int)
  have hBridge1289 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = (13375071534 : Rat) := by rfl
  have hBridge1290 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (13375071534) (1) := hBridge1289.trans hBridge1288
  have hInt1291 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1292 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1293 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1294 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1295 : (13375071534 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge1296 : (((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1290 hBridge771).trans (N3.div hInt1291 hInt1294 hInt1292 hInt1293 hInt1295)
  have hInt1297 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1298 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1299 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1300 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1301 : (2229178589 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 500000000000 * (1 : Int) := rfl
  have hBridge1302 : ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1296 hBridge2).trans (N3.div hInt1297 hInt1300 hInt1298 hInt1299 hInt1301)
  have hBridge1303 : (q11RhoFQ 2) = ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1304 : (q11RhoFQ 2) = N3.frac (2229178589) (500000000000) := hBridge1303.trans hBridge1302
  have hInt1305 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1306 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1307 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1308 : ((566617265786078281254578543 : Int) * 338100076623308334741585920 - (464587647132651507331738263 : Int) * 422625095779135418426982400) * (1690500383116541673707929600 : Int) = (-56469172518944411640377143 : Int) * 422625095779135418426982400 * 338100076623308334741585920 := rfl
  have hBridge1309 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi))) = N3.frac (-56469172518944411640377143) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1311 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1312 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1313 : ((1133234531574060617008917369 : Int) * 1690500383116541673707929600 - (2322938235650256974622139499 : Int) * 845250191558270836853964800) * (1690500383116541673707929600 : Int) = (-56469172502135740604304761 : Int) * 845250191558270836853964800 * 1690500383116541673707929600 := rfl
  have hBridge1314 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo))) = N3.frac (-56469172502135740604304761) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1316 : 0 < (500000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499999999999 rfl
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2229178589 rfl
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1320 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1321 : (845250191558270836853964800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1322 : (2229178589 : Int) * (-56469172518944411640377143 : Int) * (845250191558270836853964800000000000000 : Int) = (-125879870317778079309931095060591227 : Int) * 500000000000 * 1690500383116541673707929600 := rfl
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)))) = N3.frac (-125879870317778079309931095060591227) (845250191558270836853964800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1325 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1326 : (845250191558270836853964800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1327 : (2229178589 : Int) * (-56469172502135740604304761 : Int) * (845250191558270836853964800000000000000 : Int) = (-125879870280308549726774094451962229 : Int) * 500000000000 * 1690500383116541673707929600 := rfl
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)))) = N3.frac (-125879870280308549726774094451962229) (845250191558270836853964800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (845250191558270836853964800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1330 : (845250191558270836853964800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1331 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1332 : ((-37238519582555732209213823851380536461 : Int) * 845250191558270836853964800000000000000 + (-125879870317778079309931095060591227 : Int) * 845250191558270836853964800000000000000) * (105656273944783854606745600000000000000 : Int) = (-4670549931609188786065469368305140961 : Int) * 845250191558270836853964800000000000000 * 845250191558270836853964800000000000000 := rfl
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi))))) = N3.frac (-4670549931609188786065469368305140961) (105656273944783854606745600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (845250191558270836853964800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1335 : (845250191558270836853964800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1336 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1337 : ((-37238519577765567352480385033100415459 : Int) * 845250191558270836853964800000000000000 + (-125879870280308549726774094451962229 : Int) * 845250191558270836853964800000000000000) * (105656273944783854606745600000000000000 : Int) = (-4670549931005734487775894890944047211 : Int) * 845250191558270836853964800000000000000 * 845250191558270836853964800000000000000 := rfl
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo))))) = N3.frac (-4670549931005734487775894890944047211) (105656273944783854606745600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
  have hBridge1339 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge1340 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge1341 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge1340.trans hBridge1339
  have hInt1342 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1343 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1344 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1345 : (3000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1346 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := rfl
  have hBridge1347 : (((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1341 hBridge771).trans (N3.div hInt1342 hInt1345 hInt1343 hInt1344 hInt1346)
  have hInt1348 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1349 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1350 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1351 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1352 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := rfl
  have hBridge1353 : ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1347 hBridge2).trans (N3.div hInt1348 hInt1351 hInt1349 hInt1350 hInt1352)
  have hBridge1354 : (q11RhoFQ 3) = ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1355 : (q11RhoFQ 3) = N3.frac (0) (1) := hBridge1354.trans hBridge1353
  have hInt1356 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1357 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1358 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1359 : ((277139223056515060555527607 : Int) * 845250191558270836853964800 - (1133234531574060617008917369 : Int) * 211312547889567709213491200) * (845250191558270836853964800 : Int) = (-24677639348000374786806941 : Int) * 211312547889567709213491200 * 845250191558270836853964800 := rfl
  have hBridge1360 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi))) = N3.frac (-24677639348000374786806941) (845250191558270836853964800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1362 : (422625095779135418426982400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1363 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1364 : ((1108556892234433059970151961 : Int) * 422625095779135418426982400 - (566617265786078281254578543 : Int) * 845250191558270836853964800) * (33810007662330833474158592 : Int) = (-987105573508940101560205 : Int) * 845250191558270836853964800 * 422625095779135418426982400 := rfl
  have hBridge1365 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo))) = N3.frac (-987105573508940101560205) (33810007662330833474158592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1367 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1371 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1372 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1373 : (0 : Int) * (-24677639348000374786806941 : Int) * (1 : Int) = (0 : Int) * 1 * 845250191558270836853964800 := rfl
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1376 : (33810007662330833474158592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1377 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1378 : (0 : Int) * (-987105573508940101560205 : Int) * (1 : Int) = (0 : Int) * 1 * 33810007662330833474158592 := rfl
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1381 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1382 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1383 : ((-4670549931609188786065469368305140961 : Int) * 1 + (0 : Int) * 105656273944783854606745600000000000000) * (105656273944783854606745600000000000000 : Int) = (-4670549931609188786065469368305140961 : Int) * 105656273944783854606745600000000000000 * 1 := rfl
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi))))) = N3.frac (-4670549931609188786065469368305140961) (105656273944783854606745600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1386 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1387 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1388 : ((-4670549931005734487775894890944047211 : Int) * 1 + (0 : Int) * 105656273944783854606745600000000000000) * (105656273944783854606745600000000000000 : Int) = (-4670549931005734487775894890944047211 : Int) * 105656273944783854606745600000000000000 * 1 := rfl
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo))))) = N3.frac (-4670549931005734487775894890944047211) (105656273944783854606745600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1391 : (67620015324661666948317184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1392 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1393 : ((2532180324628835522284639661 : Int) * 67620015324661666948317184 - (104463192013749806995575661 : Int) * 1690500383116541673707929600) * (211312547889567709213491200 : Int) = (-9924934464363706575593983 : Int) * 1690500383116541673707929600 * 67620015324661666948317184 := rfl
  have hBridge1394 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))) = N3.frac (-9924934464363706575593983) (211312547889567709213491200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1396 : (6603517121548990912921600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1397 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1398 : ((2532180324632643631284160227 : Int) * 6603517121548990912921600 - (10201483595047955813902389 : Int) * 1690500383116541673707929600) * (1690500383116541673707929600 : Int) = (-79399475699633057074851357 : Int) * 1690500383116541673707929600 * 6603517121548990912921600 := rfl
  have hBridge1399 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))) = N3.frac (-79399475699633057074851357) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1401 : (845250191558270836853964800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1402 : (26007698201792948826275840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1403 : ((2509472257216559398457187961 : Int) * 845250191558270836853964800 - (1201714751999228348197158173 : Int) * 1690500383116541673707929600) * (26007698201792948826275840 : Int) = (1631426972586195416351871 : Int) * 1690500383116541673707929600 * 845250191558270836853964800 := rfl
  have hBridge1404 : (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi))) = N3.frac (1631426972586195416351871) (26007698201792948826275840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (65019245504482372065689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1406 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1407 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1408 : ((96518163741189461506168477 : Int) * 338100076623308334741585920 - (480685900797874287685818531 : Int) * 65019245504482372065689600) * (1690500383116541673707929600 : Int) = (106042753281554560731287747 : Int) * 65019245504482372065689600 * 338100076623308334741585920 := rfl
  have hBridge1409 : (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo))) = N3.frac (106042753281554560731287747) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1411 : (26007698201792948826275840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1412 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1413 : ((-9924934464363706575593983 : Int) * 26007698201792948826275840 + (1631426972586195416351871 : Int) * 211312547889567709213491200) * (1690500383116541673707929600 : Int) = (26643277503193049458119751 : Int) * 211312547889567709213491200 * 26007698201792948826275840 := rfl
  have hBridge1414 : ((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi)))) = N3.frac (26643277503193049458119751) (1690500383116541673707929600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1416 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1417 : (169050038311654167370792960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1418 : ((-79399475699633057074851357 : Int) * 1690500383116541673707929600 + (106042753281554560731287747 : Int) * 1690500383116541673707929600) * (169050038311654167370792960 : Int) = (2664327758192150365643639 : Int) * 1690500383116541673707929600 * 1690500383116541673707929600 := rfl
  have hBridge1419 : ((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo)))) = N3.frac (2664327758192150365643639) (169050038311654167370792960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1422 : (644874718901268643840000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1423 : (-6809224471875 : Int) * (157148464642155793327314923 : Int) * (644874718901268643840000000000000000 : Int) = (-342418934770864125657810433784474013 : Int) * 30750022835792 * 65536000000000000000000000 := rfl
  have hBridge1424 : (q11EdgeS002G033082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-342418934770864125657810433784474013) (644874718901268643840000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (30750022835792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1427 : (5158997751210149150720000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1428 : (-6809224471875 : Int) * (1257187716482548928405104471 : Int) * (5158997751210149150720000000000000000 : Int) = (-2739351476740358867095390296831736401 : Int) * 30750022835792 * 524288000000000000000000000 := rfl
  have hBridge1429 : (q11EdgeS002G033082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-2739351476740358867095390296831736401) (5158997751210149150720000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1431 : (65019245504482372065689600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1432 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1433 : ((2465963950783849652816361307 : Int) * 65019245504482372065689600 - (96518163741189461506168477 : Int) * 1690500383116541673707929600) * (338100076623308334741585920 : Int) = (-8701661297415269268803819 : Int) * 1690500383116541673707929600 * 65019245504482372065689600 := rfl
  have hBridge1434 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi))) = N3.frac (-8701661297415269268803819) (338100076623308334741585920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1436 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1437 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1438 : ((2465963950787657761815881873 : Int) * 1690500383116541673707929600 - (2509472257216559398457187961 : Int) * 1690500383116541673707929600) * (211312547889567709213491200 : Int) = (-5438538303612704580163261 : Int) * 1690500383116541673707929600 * 1690500383116541673707929600 := rfl
  have hBridge1439 : (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo))) = N3.frac (-5438538303612704580163261) (211312547889567709213491200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (644874718901268643840000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1441 : (338100076623308334741585920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1442 : (10317995502420298301440000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1443 : ((-342418934770864125657810433784474013 : Int) * 338100076623308334741585920 + (-8701661297415269268803819 : Int) * 644874718901268643840000000000000000) * (10317995502420298301440000000000000000 : Int) = (-5744256584794985351003599112182443583 : Int) * 644874718901268643840000000000000000 * 338100076623308334741585920 := rfl
  have hBridge1444 : ((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)))) = N3.frac (-5744256584794985351003599112182443583) (10317995502420298301440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (5158997751210149150720000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1446 : (211312547889567709213491200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1447 : (5158997751210149150720000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1448 : ((-2739351476740358867095390296831736401 : Int) * 211312547889567709213491200 + (-5438538303612704580163261 : Int) * 5158997751210149150720000000000000000) * (5158997751210149150720000000000000000 : Int) = (-2872128290793403412509532411089548901 : Int) * 5158997751210149150720000000000000000 * 211312547889567709213491200 := rfl
  have hBridge1449 : ((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)))) = N3.frac (-2872128290793403412509532411089548901) (5158997751210149150720000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (10317995502420298301440000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1451 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1452 : (10317995502420298301440000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1453 : ((-5744256584794985351003599112182443583 : Int) * 1 + (0 : Int) * 10317995502420298301440000000000000000) * (10317995502420298301440000000000000000 : Int) = (-5744256584794985351003599112182443583 : Int) * 10317995502420298301440000000000000000 * 1 := rfl
  have hBridge1454 : (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)))) + (0 : Rat)) = N3.frac (-5744256584794985351003599112182443583) (10317995502420298301440000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (5158997751210149150720000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1456 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1457 : (5158997751210149150720000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1458 : ((-2872128290793403412509532411089548901 : Int) * 1 + (0 : Int) * 5158997751210149150720000000000000000) * (5158997751210149150720000000000000000 : Int) = (-2872128290793403412509532411089548901 : Int) * 5158997751210149150720000000000000000 * 1 := rfl
  have hBridge1459 : (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)))) + (0 : Rat)) = N3.frac (-2872128290793403412509532411089548901) (5158997751210149150720000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (1690500383116541673707929600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1461 : (5158997751210149150720000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1462 : (10317995502420298301440000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1463 : ((26643277503193049458119751 : Int) * 5158997751210149150720000000000000000 - (-2872128290793403412509532411089548901 : Int) * 1690500383116541673707929600) * (10317995502420298301440000000000000000 : Int) = (5906874242128756589778096505528707177 : Int) * 1690500383116541673707929600 * 5158997751210149150720000000000000000 := rfl
  have hBridge1464 : (((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)))) + (0 : Rat))) = N3.frac (5906874242128756589778096505528707177) (10317995502420298301440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (169050038311654167370792960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1466 : (10317995502420298301440000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1467 : (793691961724638330880000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1468 : ((2664327758192150365643639 : Int) * 10317995502420298301440000000000000000 - (-5744256584794985351003599112182443583 : Int) * 169050038311654167370792960) * (793691961724638330880000000000000000 : Int) = (454374941985958112776473326951233641 : Int) * 169050038311654167370792960 * 10317995502420298301440000000000000000 := rfl
  have hBridge1469 : (((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)))) + (0 : Rat))) = N3.frac (454374941985958112776473326951233641) (793691961724638330880000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1471 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1475 : (211312547889567709213491200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1476 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1477 : (2 : Int) * (-4868251815059288403037264802503823297 : Int) * (105656273944783854606745600000000000000 : Int) = (-4868251815059288403037264802503823297 : Int) * 1 * 211312547889567709213491200000000000000 := rfl
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi)))))) = N3.frac (-4868251815059288403037264802503823297) (105656273944783854606745600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1480 : (633937643668703127640473600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1481 : (316968821834351563820236800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1482 : (2 : Int) * (-14604755269248454652789933244431626063 : Int) * (316968821834351563820236800000000000000 : Int) = (-14604755269248454652789933244431626063 : Int) * 1 * 633937643668703127640473600000000000000 := rfl
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo)))))) = N3.frac (-14604755269248454652789933244431626063) (316968821834351563820236800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (10317995502420298301440000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1485 : (316968821834351563820236800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1486 : (7924220545858789095505920000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1487 : ((5906874242128756589778096505528707177 : Int) * 316968821834351563820236800000000000000 - (-14604755269248454652789933244431626063 : Int) * 10317995502420298301440000000000000000) * (7924220545858789095505920000000000000000 : Int) = (4901598299686096427269326447356837763511 : Int) * 10317995502420298301440000000000000000 * 316968821834351563820236800000000000000 := rfl
  have hBridge1488 : ((((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))))))) = N3.frac (4901598299686096427269326447356837763511) (7924220545858789095505920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (793691961724638330880000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1490 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1491 : (2641406848619596365168640000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1492 : ((454374941985958112776473326951233641 : Int) * 105656273944783854606745600000000000000 - (-4868251815059288403037264802503823297 : Int) * 793691961724638330880000000000000000) * (2641406848619596365168640000000000000000 : Int) = (1633866102305750809396034852156301139673 : Int) * 793691961724638330880000000000000000 * 105656273944783854606745600000000000000 := rfl
  have hBridge1493 : ((((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))))))) = N3.frac (1633866102305750809396034852156301139673) (2641406848619596365168640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (7924220545858789095505920000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1495 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1496 : (495263784116174318469120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1497 : ((4901598299686096427269326447356837763511 : Int) * 105656273944783854606745600000000000000 - (-4670549931005734487775894890944047211 : Int) * 7924220545858789095505920000000000000000) * (495263784116174318469120000000000000000 : Int) = (328243096531970407115782410261102581521 : Int) * 7924220545858789095505920000000000000000 * 105656273944783854606745600000000000000 := rfl
  have hBridge1498 : (((((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)))))) = N3.frac (328243096531970407115782410261102581521) (495263784116174318469120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (2641406848619596365168640000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1500 : (105656273944783854606745600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1501 : (1320703424309798182584320000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1502 : ((1633866102305750809396034852156301139673 : Int) * 105656273944783854606745600000000000000 - (-4670549931609188786065469368305140961 : Int) * 2641406848619596365168640000000000000000) * (1320703424309798182584320000000000000000 : Int) = (875314925297990264523835793181964831849 : Int) * 2641406848619596365168640000000000000000 * 105656273944783854606745600000000000000 := rfl
  have hBridge1503 : (((((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)))))) = N3.frac (875314925297990264523835793181964831849) (1320703424309798182584320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1505 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1506 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1507 : (2 : Int) * (270414683725 : Int) * (549755813888 : Int) = (270414683725 : Int) * 1 * 1099511627776 := rfl
  have hBridge1508 : ((2 : Rat) * q11LiteralS002G033082FS48.d.lo) = N3.frac (270414683725) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1510 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1511 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1512 : (2 : Int) * (270414684637 : Int) * (549755813888 : Int) = (270414684637 : Int) * 1 * 1099511627776 := rfl
  have hBridge1513 : ((2 : Rat) * q11LiteralS002G033082FS48.d.hi) = N3.frac (270414684637) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (495263784116174318469120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1515 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1516 : (495263784116174318469120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1517 : ((328243096531970407115782410261102581521 : Int) * 549755813888 - (270414684637 : Int) * 495263784116174318469120000000000000000) * (495263784116174318469120000000000000000 : Int) = (84632030290137141994859441511102581521 : Int) * 495263784116174318469120000000000000000 * 549755813888 := rfl
  have hBridge1518 : ((((((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS002G033082FS48.d.hi)) = N3.frac (84632030290137141994859441511102581521) (495263784116174318469120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (1320703424309798182584320000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1520 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1521 : (1320703424309798182584320000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1522 : ((875314925297990264523835793181964831849 : Int) * 549755813888 - (270414683725 : Int) * 1320703424309798182584320000000000000000) * (1320703424309798182584320000000000000000 : Int) = (225685417510707351251554543181964831849 : Int) * 1320703424309798182584320000000000000000 * 549755813888 := rfl
  have hBridge1523 : ((((((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS002G033082FS48.d.lo)) = N3.frac (225685417510707351251554543181964831849) (1320703424309798182584320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS002G033082D.lo = N3.frac (84632030290137141994859441511102581521) (495263784116174318469120000000000000000) := rfl
  have hBridge1525 : q11EdgeS002G033082D.hi = N3.frac (225685417510707351251554543181964831849) (1320703424309798182584320000000000000000) := rfl
  have hInt1526 : (495263784116174318469120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1527 : (495263784116174318469120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1528 : (84632030290137141994859441511102581521 : Int) * 495263784116174318469120000000000000000 = (84632030290137141994859441511102581521 : Int) * 495263784116174318469120000000000000000 := rfl
  have hBridge1529 : ((((((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.hi)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS002G033082FS48.d.hi)) = q11EdgeS002G033082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (1320703424309798182584320000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1531 : (1320703424309798182584320000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1532 : (225685417510707351251554543181964831849 : Int) * 1320703424309798182584320000000000000000 = (225685417510707351251554543181964831849 : Int) * 1320703424309798182584320000000000000000 := rfl
  have hBridge1533 : ((((((((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.hi)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.lo))) + (((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E2.l.hi) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E2.a.lo)))) - (((q11EdgeS002G033082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * q11EdgeS002G033082E0.l.lo) + (q11EdgeS002G033082Yp * q11EdgeS002G033082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 0 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 0 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 5 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 5 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 6 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 6 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 7 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 7 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082PE.getD 8 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 0 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 1 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 2 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 4 dflt).l.hi) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 4 dflt).a.lo)) - ((q11EdgeS002G033082Xp * (q11EdgeS002G033082FE.getD 3 dflt).l.lo) + (q11EdgeS002G033082Yp * (q11EdgeS002G033082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS002G033082FS48.d.lo)) = q11EdgeS002G033082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS002G033082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS002G033082C q11LiteralS002G033082S = q11EdgeS002G033082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS002G033082C q11LiteralS002G033082S q11EdgeS002G033082X q11EdgeS002G033082Y q11EdgeS002G033082PE q11EdgeS002G033082FE q11EdgeS002G033082E0 q11EdgeS002G033082E2 q11LiteralS002G033082FS48 q11EdgeS002G033082W
    q11EdgeS002G033082X_exact q11EdgeS002G033082Y_exact q11EdgeS002G033082PE_exact q11EdgeS002G033082FE_exact q11EdgeS002G033082E0_exact q11EdgeS002G033082E2_exact q11LiteralS002G033082FS48_exact q11EdgeS002G033082WCore_exact
theorem q11EdgeS002G033082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS002G033082C q11LiteralS002G033082S = (q11EdgeS002G033082W, q11EdgeS002G033082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS002G033082C q11LiteralS002G033082S q11EdgeS002G033082X q11EdgeS002G033082Y q11EdgeS002G033082Xp q11EdgeS002G033082Yp q11EdgeS002G033082PE q11EdgeS002G033082FE q11EdgeS002G033082E0 q11EdgeS002G033082E2 q11LiteralS002G033082FS48 q11EdgeS002G033082W q11EdgeS002G033082D
    q11EdgeS002G033082X_exact q11EdgeS002G033082Y_exact q11EdgeS002G033082Xp_exact q11EdgeS002G033082Yp_exact q11EdgeS002G033082PE_exact q11EdgeS002G033082FE_exact q11EdgeS002G033082E0_exact q11EdgeS002G033082E2_exact q11LiteralS002G033082FS48_exact q11EdgeS002G033082WCore_exact q11EdgeS002G033082DCore_exact
def q11EdgeS002G033082TAtanMagnitude : Rat := ((170457 : Rat) / 1953125)
def q11EdgeS002G033082TAtanReduced : Rat := ((170457 : Rat) / 1953125)
def q11EdgeS002G033082TAtanRatio : Rat := ((170457 : Rat) / 1953125)
def q11EdgeS002G033082TAtanDown : Rat := ((47979380105 : Rat) / 549755813888)
def q11EdgeS002G033082TAtanUp : Rat := ((95958760211 : Rat) / 1099511627776)
def q11EdgeS002G033082TAtanIndex : Nat := 0
theorem q11EdgeS002G033082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS002G033082T = q11EdgeS002G033082TAtanMagnitude := by
  have hBridge1 : q11LiteralS002G033082T = N3.frac (170457) (1953125) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt5 : (0 : Int) * 1953125 ≤ (170457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170457 rfl
  have hBridge6 : (0 : Rat) ≤ q11LiteralS002G033082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082TAtanMagnitude = N3.frac (170457) (1953125) := rfl
  have hInt8 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (170457 : Int) * 1953125 = (170457 : Int) * 1953125 := rfl
  have hBridge11 : q11LiteralS002G033082T = q11EdgeS002G033082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS002G033082TAtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082TAtanMagnitude = q11EdgeS002G033082TAtanReduced := by
  have hBridge1 : q11EdgeS002G033082TAtanMagnitude = N3.frac (170457) (1953125) := rfl
  have hBridge2 : q11EdgeS002G033082TAtanReduced = N3.frac (170457) (1953125) := rfl
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : (170457 : Int) * 1 ≤ (1 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782668 rfl
  have hBridge7 : q11EdgeS002G033082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS002G033082TAtanMagnitude) = q11EdgeS002G033082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS002G033082TAtanMagnitude) = N3.frac (170457) (1953125) := hBridge8.trans hBridge1
  have hInt10 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (170457 : Int) * 1953125 = (170457 : Int) * 1953125 := rfl
  have hBridge13 : (q11AtanPArg082 q11EdgeS002G033082TAtanMagnitude) = q11EdgeS002G033082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G033082TAtanIndex_exact : atIdx q11EdgeS002G033082TAtanReduced = q11EdgeS002G033082TAtanIndex := by
  have hBridge1 : q11EdgeS002G033082TAtanReduced = N3.frac (170457) (1953125) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hBridge10 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge17 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge19 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge25 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge19).trans (N3.div hInt20 hInt23 hInt21 hInt22 hInt24)
  have hInt26 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt27 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt28 : (170457 : Int) * 8 < (1 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 589468 rfl
  have hBridge29 : q11EdgeS002G033082TAtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt26 hInt27 hInt28
  simp only [atIdx, if_pos hBridge29, q11EdgeS002G033082TAtanIndex]
theorem q11EdgeS002G033082TAtanRatio_exact : (q11EdgeS002G033082TAtanReduced - (q11EdgeS002G033082TAtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082TAtanReduced * ((q11EdgeS002G033082TAtanIndex : Rat) / 4)) = q11EdgeS002G033082TAtanRatio := by
  have hBridge1 : q11EdgeS002G033082TAtanReduced = N3.frac (170457) (1953125) := rfl
  have hBridge2 : q11EdgeS002G033082TAtanRatio = N3.frac (170457) (1953125) := rfl
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge5 : (q11EdgeS002G033082TAtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS002G033082TAtanIndex : Rat) = N3.frac (0) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge13 : ((q11EdgeS002G033082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : ((170457 : Int) * 1 - (0 : Int) * 1953125) * (1953125 : Int) = (170457 : Int) * 1953125 * 1 := rfl
  have hBridge18 : (q11EdgeS002G033082TAtanReduced - ((q11EdgeS002G033082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (170457) (1953125) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170457 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1953125 * 1 := rfl
  have hBridge23 : (q11EdgeS002G033082TAtanReduced * ((q11EdgeS002G033082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge28 : ((1 : Rat) + (q11EdgeS002G033082TAtanReduced * ((q11EdgeS002G033082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (170457 : Int) * 1 * (1953125 : Int) = (170457 : Int) * 1953125 * (1 : Int) := rfl
  have hBridge34 : ((q11EdgeS002G033082TAtanReduced - ((q11EdgeS002G033082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082TAtanReduced * ((q11EdgeS002G033082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (170457) (1953125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (170457 : Int) * 1953125 = (170457 : Int) * 1953125 := rfl
  have hBridge38 : ((q11EdgeS002G033082TAtanReduced - ((q11EdgeS002G033082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082TAtanReduced * ((q11EdgeS002G033082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082TAtanDown_exact : rdn q11EdgeS002G033082TAtanRatio = q11EdgeS002G033082TAtanDown := by
  have hBridge1 : q11EdgeS002G033082TAtanRatio = N3.frac (170457) (1953125) := rfl
  have hInt2 : 0 < (1953125 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95958760210 : Int) * 1953125 ≤ (170457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 657382 rfl
  have hInt4 : (170457 : Int) * 1099511627776 < ((95958760210 : Int)+1) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1295742 rfl
  have hBridge5 : ⌊q11EdgeS002G033082TAtanRatio * (1099511627776 : Rat)⌋ = (95958760210 : Int) := N3.floor_mul (95958760210 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS002G033082TAtanRatio) = N3.frac (95958760210) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (95958760210 : Int) * 549755813888 = (47979380105 : Int) * 1099511627776 := rfl
  have hBridge11 : (rdn q11EdgeS002G033082TAtanRatio) = q11EdgeS002G033082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS002G033082TAtanUp_exact : rup q11EdgeS002G033082TAtanRatio = q11EdgeS002G033082TAtanUp := by
  have hBridge1 : q11EdgeS002G033082TAtanRatio = N3.frac (170457) (1953125) := rfl
  have hBridge2 : (-q11EdgeS002G033082TAtanRatio) = N3.frac (-170457) (1953125) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (170457) (1953125))
  have hInt3 : 0 < (1953125 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt4 : (-95958760211 : Int) * 1953125 ≤ (-170457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1295743 rfl
  have hInt5 : (-170457 : Int) * 1099511627776 < ((-95958760211 : Int)+1) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657381 rfl
  have hBridge6 : ⌊(-q11EdgeS002G033082TAtanRatio) * (1099511627776 : Rat)⌋ = (-95958760211 : Int) := N3.floor_mul (-95958760211 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS002G033082TAtanRatio) = N3.frac (95958760211) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G033082TAtanUp = N3.frac (95958760211) (1099511627776) := rfl
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (95958760211 : Int) * 1099511627776 = (95958760211 : Int) * 1099511627776 := rfl
  have hBridge12 : (rup q11EdgeS002G033082TAtanRatio) = q11EdgeS002G033082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS002G033082TAtanH0 : Rat := ((1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G033082TAtanH1 : Rat := ((1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G033082TAtanH2 : Rat := ((19028167300470556261079547222135915777445897859419122688740175201976523637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G033082TAtanH3 : Rat := ((8989803015859799504224996359010739855743667783839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G033082TAtanH4 : Rat := ((3303827815702889602142759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G033082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082TAtanP1 : Rat := ((2302020915260069811025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G033082TAtanP2 : Rat := ((5299300294294809513746931482356579211550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G033082TAtanP3 : Rat := ((12199100113710494702688394285335335443133847008535289540970640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G033082TAtanP4 : Rat := ((28082583609113054721833134741495854239882759575509224264186198432662565377416937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G033082TAtanP5 : Rat := ((64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G033082TAtanP6 : Rat := ((148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G033082TAtanH6_exact : hsum (-q11EdgeS002G033082TAtanDown ^ 2) 6 0 = q11EdgeS002G033082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS002G033082TAtanH6 = N3.frac (0) (1) := rfl
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge6 : (0 : Rat) = q11EdgeS002G033082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS002G033082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS002G033082TAtanH5_exact : hsum (-q11EdgeS002G033082TAtanDown ^ 2) 5 1 = q11EdgeS002G033082TAtanH5 := by
  have hBridge1 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (-2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082TAtanH6 = N3.frac (0) (1) := rfl
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (-2302020915260069811025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082TAtanH5 = N3.frac (1) (11) := rfl
  have hInt23 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH6)) = q11EdgeS002G033082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS002G033082TAtanDown ^ 2) 5 0 q11EdgeS002G033082TAtanH6 q11EdgeS002G033082TAtanH5
    q11EdgeS002G033082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_28c0c5216d17b3f0 : q11EdgeS002G033082TAtanH4 = N3.frac (3303827815702889602142759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanH4_exact : hsum (-q11EdgeS002G033082TAtanDown ^ 2) 4 2 = q11EdgeS002G033082TAtanH4 := by
  have hBridge1 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (-2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082TAtanH5 = N3.frac (1) (11) := rfl
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-2302020915260069811025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2302020915260069811025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH5) = N3.frac (-2302020915260069811025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2302020915260069811025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303827815702889602142759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH5)) = N3.frac (3303827815702889602142759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082TAtanH4 = N3.frac (3303827815702889602142759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_28c0c5216d17b3f0
  have hInt23 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (3303827815702889602142759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303827815702889602142759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH5)) = q11EdgeS002G033082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS002G033082TAtanDown ^ 2) 4 1 q11EdgeS002G033082TAtanH5 q11EdgeS002G033082TAtanH4
    q11EdgeS002G033082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_18ab2f014d54eedb : q11EdgeS002G033082TAtanH3 = N3.frac (8989803015859799504224996359010739855743667783839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanH3_exact : hsum (-q11EdgeS002G033082TAtanDown ^ 2) 3 3 = q11EdgeS002G033082TAtanH3 := by
  have hBridge1 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (-2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082TAtanH4 = N3.frac (3303827815702889602142759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_28c0c5216d17b3f0
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-2302020915260069811025 : Int) * (3303827815702889602142759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7605480732166043165757649060180189768202117975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH4) = N3.frac (-7605480732166043165757649060180189768202117975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7605480732166043165757649060180189768202117975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8989803015859799504224996359010739855743667783839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH4)) = N3.frac (8989803015859799504224996359010739855743667783839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082TAtanH3 = N3.frac (8989803015859799504224996359010739855743667783839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_18ab2f014d54eedb
  have hInt23 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (8989803015859799504224996359010739855743667783839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8989803015859799504224996359010739855743667783839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH4)) = q11EdgeS002G033082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS002G033082TAtanDown ^ 2) 3 2 q11EdgeS002G033082TAtanH4 q11EdgeS002G033082TAtanH3
    q11EdgeS002G033082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_37a76f428fff01a0 : q11EdgeS002G033082TAtanH2 = N3.frac (19028167300470556261079547222135915777445897859419122688740175201976523637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanH2_exact : hsum (-q11EdgeS002G033082TAtanDown ^ 2) 2 4 = q11EdgeS002G033082TAtanH2 := by
  have hBridge1 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (-2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082TAtanH3 = N3.frac (8989803015859799504224996359010739855743667783839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_18ab2f014d54eedb
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-2302020915260069811025 : Int) * (8989803015859799504224996359010739855743667783839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20694714566577311537919205619199755349715242287437768434068389279024975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH3) = N3.frac (-20694714566577311537919205619199755349715242287437768434068389279024975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20694714566577311537919205619199755349715242287437768434068389279024975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19028167300470556261079547222135915777445897859419122688740175201976523637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH3)) = N3.frac (19028167300470556261079547222135915777445897859419122688740175201976523637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082TAtanH2 = N3.frac (19028167300470556261079547222135915777445897859419122688740175201976523637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37a76f428fff01a0
  have hInt23 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (19028167300470556261079547222135915777445897859419122688740175201976523637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19028167300470556261079547222135915777445897859419122688740175201976523637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH3)) = q11EdgeS002G033082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS002G033082TAtanDown ^ 2) 2 3 q11EdgeS002G033082TAtanH3 q11EdgeS002G033082TAtanH2
    q11EdgeS002G033082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_fcc47869572d1fa3 : q11EdgeS002G033082TAtanH1 = N3.frac (1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanH1_exact : hsum (-q11EdgeS002G033082TAtanDown ^ 2) 1 5 = q11EdgeS002G033082TAtanH1 := by
  have hBridge1 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (-2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082TAtanH2 = N3.frac (19028167300470556261079547222135915777445897859419122688740175201976523637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_37a76f428fff01a0
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-2302020915260069811025 : Int) * (19028167300470556261079547222135915777445897859419122688740175201976523637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-8760647820950192345734956028896523500182478693288444158778300313929250802293858712752207139585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH2) = N3.frac (-8760647820950192345734956028896523500182478693288444158778300313929250802293858712752207139585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-8760647820950192345734956028896523500182478693288444158778300313929250802293858712752207139585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH2)) = N3.frac (1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082TAtanH1 = N3.frac (1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fcc47869572d1fa3
  have hInt23 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH2)) = q11EdgeS002G033082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS002G033082TAtanDown ^ 2) 1 4 q11EdgeS002G033082TAtanH2 q11EdgeS002G033082TAtanH1
    q11EdgeS002G033082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5eec0390b0c64e0d : q11EdgeS002G033082TAtanH0 = N3.frac (1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanH0_exact : hsum (-q11EdgeS002G033082TAtanDown ^ 2) 0 6 = q11EdgeS002G033082TAtanH0 := by
  have hBridge1 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (-2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082TAtanH1 = N3.frac (1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fcc47869572d1fa3
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-2302020915260069811025 : Int) * (1918633904123308514815397911647535267410851680151972453723122525494401829882581012597029988494591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-4416735376018939696974140170405762241422252609075294004465924892116511760682223313773218542282120579954811205604665775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH1) = N3.frac (-4416735376018939696974140170405762241422252609075294004465924892116511760682223313773218542282120579954811205604665775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-4416735376018939696974140170405762241422252609075294004465924892116511760682223313773218542282120579954811205604665775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH1)) = N3.frac (1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082TAtanH0 = N3.frac (1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5eec0390b0c64e0d
  have hInt23 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS002G033082TAtanDown ^ 2)) * q11EdgeS002G033082TAtanH1)) = q11EdgeS002G033082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS002G033082TAtanDown ^ 2) 0 5 q11EdgeS002G033082TAtanH1 q11EdgeS002G033082TAtanH0
    q11EdgeS002G033082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS002G033082TAtanP0_exact : (q11EdgeS002G033082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS002G033082TAtanP0 = N3.frac (1) (1) := rfl
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_73ddb152e0d3f218 : q11EdgeS002G033082TAtanP1 = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanP1_exact : (q11EdgeS002G033082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082TAtanP1 := by
  have hBridge1 : q11EdgeS002G033082TAtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge9 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (2302020915260069811025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS002G033082TAtanP0 * (q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS002G033082TAtanP1 = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73ddb152e0d3f218
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2302020915260069811025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2302020915260069811025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082TAtanP0 * (q11EdgeS002G033082TAtanDown ^ 2)) = q11EdgeS002G033082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082TAtanDown ^ 2) 0 q11EdgeS002G033082TAtanP0 q11EdgeS002G033082TAtanP1 q11EdgeS002G033082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_76b4dc5e33dd7436 : q11EdgeS002G033082TAtanP2 = N3.frac (5299300294294809513746931482356579211550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanP2_exact : (q11EdgeS002G033082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082TAtanP2 := by
  have hBridge1 : q11EdgeS002G033082TAtanP1 = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_73ddb152e0d3f218
  have hBridge2 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge9 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2302020915260069811025 : Int) * (2302020915260069811025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5299300294294809513746931482356579211550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS002G033082TAtanP1 * (q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (5299300294294809513746931482356579211550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS002G033082TAtanP2 = N3.frac (5299300294294809513746931482356579211550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_76b4dc5e33dd7436
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5299300294294809513746931482356579211550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5299300294294809513746931482356579211550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082TAtanP1 * (q11EdgeS002G033082TAtanDown ^ 2)) = q11EdgeS002G033082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082TAtanDown ^ 2) 1 q11EdgeS002G033082TAtanP1 q11EdgeS002G033082TAtanP2 q11EdgeS002G033082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_d7ac0ca033f8c6fe : q11EdgeS002G033082TAtanP3 = N3.frac (12199100113710494702688394285335335443133847008535289540970640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanP3_exact : (q11EdgeS002G033082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082TAtanP3 := by
  have hBridge1 : q11EdgeS002G033082TAtanP2 = N3.frac (5299300294294809513746931482356579211550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_76b4dc5e33dd7436
  have hBridge2 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge9 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (5299300294294809513746931482356579211550625 : Int) * (2302020915260069811025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12199100113710494702688394285335335443133847008535289540970640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS002G033082TAtanP2 * (q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (12199100113710494702688394285335335443133847008535289540970640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS002G033082TAtanP3 = N3.frac (12199100113710494702688394285335335443133847008535289540970640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7ac0ca033f8c6fe
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12199100113710494702688394285335335443133847008535289540970640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12199100113710494702688394285335335443133847008535289540970640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082TAtanP2 * (q11EdgeS002G033082TAtanDown ^ 2)) = q11EdgeS002G033082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082TAtanDown ^ 2) 2 q11EdgeS002G033082TAtanP2 q11EdgeS002G033082TAtanP3 q11EdgeS002G033082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_64fbe65d5a351f35 : q11EdgeS002G033082TAtanP4 = N3.frac (28082583609113054721833134741495854239882759575509224264186198432662565377416937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanP4_exact : (q11EdgeS002G033082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082TAtanP4 := by
  have hBridge1 : q11EdgeS002G033082TAtanP3 = N3.frac (12199100113710494702688394285335335443133847008535289540970640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d7ac0ca033f8c6fe
  have hBridge2 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge9 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (12199100113710494702688394285335335443133847008535289540970640625 : Int) * (2302020915260069811025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (28082583609113054721833134741495854239882759575509224264186198432662565377416937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS002G033082TAtanP3 * (q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (28082583609113054721833134741495854239882759575509224264186198432662565377416937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS002G033082TAtanP4 = N3.frac (28082583609113054721833134741495854239882759575509224264186198432662565377416937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64fbe65d5a351f35
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28082583609113054721833134741495854239882759575509224264186198432662565377416937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (28082583609113054721833134741495854239882759575509224264186198432662565377416937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082TAtanP3 * (q11EdgeS002G033082TAtanDown ^ 2)) = q11EdgeS002G033082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082TAtanDown ^ 2) 3 q11EdgeS002G033082TAtanP3 q11EdgeS002G033082TAtanP4 q11EdgeS002G033082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_56ade7e2c3f05bee : q11EdgeS002G033082TAtanP5 = N3.frac (64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanP5_exact : (q11EdgeS002G033082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082TAtanP5 := by
  have hBridge1 : q11EdgeS002G033082TAtanP4 = N3.frac (28082583609113054721833134741495854239882759575509224264186198432662565377416937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_64fbe65d5a351f35
  have hBridge2 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge9 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (28082583609113054721833134741495854239882759575509224264186198432662565377416937890625 : Int) * (2302020915260069811025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS002G033082TAtanP4 * (q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS002G033082TAtanP5 = N3.frac (64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_56ade7e2c3f05bee
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082TAtanP4 * (q11EdgeS002G033082TAtanDown ^ 2)) = q11EdgeS002G033082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082TAtanDown ^ 2) 4 q11EdgeS002G033082TAtanP4 q11EdgeS002G033082TAtanP5 q11EdgeS002G033082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_bd65413ef2ae81b3 : q11EdgeS002G033082TAtanP6 = N3.frac (148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanP6_exact : (q11EdgeS002G033082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082TAtanP6 := by
  have hBridge1 : q11EdgeS002G033082TAtanP5 = N3.frac (64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_56ade7e2c3f05bee
  have hBridge2 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (47979380105 : Int) * (47979380105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2302020915260069811025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS002G033082TAtanDown ^ 2) = (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanDown) := pow_two q11EdgeS002G033082TAtanDown
  have hBridge9 : (q11EdgeS002G033082TAtanDown ^ 2) = N3.frac (2302020915260069811025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (64646694822717868781515177924304202139805728728726010332540307418860693938164364264771263261724005869140625 : Int) * (2302020915260069811025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS002G033082TAtanP5 * (q11EdgeS002G033082TAtanDown ^ 2)) = N3.frac (148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS002G033082TAtanP6 = N3.frac (148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd65413ef2ae81b3
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082TAtanP5 * (q11EdgeS002G033082TAtanDown ^ 2)) = q11EdgeS002G033082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082TAtanDown ^ 2) 5 q11EdgeS002G033082TAtanP5 q11EdgeS002G033082TAtanP6 q11EdgeS002G033082TAtanP5_exact hBridge19
def q11EdgeS002G033082TAtanSeries : QI := ⟨((328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Rat) / (9009 * 2 ^ 507)), ((328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G033082TAtanShifted : QI := ⟨((328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Rat) / (9009 * 2 ^ 507)), ((328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G033082TAtanPositive : QI := ⟨((328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Rat) / (9009 * 2 ^ 507)), ((328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G033082TAtanValue : QI := ⟨((47858118177 : Rat) / 549755813888), ((23929059089 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_7f27252eda172b84 : q11EdgeS002G033082TAtanSeries.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_a3782bcc03a2893d : q11EdgeS002G033082TAtanSeries.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS002G033082TAtanSeries_exact : atser q11EdgeS002G033082TAtanRatio = q11EdgeS002G033082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS002G033082TAtanRatio q11EdgeS002G033082TAtanDown q11EdgeS002G033082TAtanUp q11EdgeS002G033082TAtanH0 q11EdgeS002G033082TAtanP6 q11EdgeS002G033082TAtanSeries
    q11EdgeS002G033082TAtanDown_exact q11EdgeS002G033082TAtanUp_exact q11EdgeS002G033082TAtanH0_exact q11EdgeS002G033082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS002G033082TAtanSeries.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f27252eda172b84
      have hBridge3 : q11EdgeS002G033082TAtanSeries.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3782bcc03a2893d
      have hBridge4 : q11EdgeS002G033082TAtanDown = N3.frac (47979380105) (549755813888) := rfl
      have hBridge5 : q11EdgeS002G033082TAtanUp = N3.frac (95958760211) (1099511627776) := rfl
      have hBridge6 : q11EdgeS002G033082TAtanH0 = N3.frac (1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5eec0390b0c64e0d
      have hBridge7 : q11EdgeS002G033082TAtanP6 = N3.frac (148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_bd65413ef2ae81b3
      have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
      have hInt10 : (0 : Int) * 549755813888 ≤ (47979380105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47979380105 rfl
      have hBridge11 : (0 : Rat) ≤ q11EdgeS002G033082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt15 : (47979380105 : Int) * (1743141043446469002326025846351163797241474343514608196612376784172989740248762061723672318394373657921100753420483237457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (83634826700144455482700523216136815136963847998092728285413799075313422821660572215143545640710237026795737148363244142730376592985 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanH0) = N3.frac (83634826700144455482700523216136815136963847998092728285413799075313422821660572215143545640710237026795737148363244142730376592985) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := rfl
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt22 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (47979380105 : Int) * (148818043584331404785208586982593959484163587175456313590706079754932938075686589438480814969188105969671559148265268222900390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7140197479615093092478138676547830600967654477091521796590564395896372684717794133519949535156849999563891338382609355436315707349853515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanP6) = N3.frac (7140197479615093092478138676547830600967654477091521796590564395896372684717794133519949535156849999563891338382609355436315707349853515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt28 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt30 : (7140197479615093092478138676547830600967654477091521796590564395896372684717794133519949535156849999563891338382609355436315707349853515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7140197479615093092478138676547830600967654477091521796590564395896372684717794133519949535156849999563891338382609355436315707349853515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (7140197479615093092478138676547830600967654477091521796590564395896372684717794133519949535156849999563891338382609355436315707349853515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt33 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt35 : ((83634826700144455482700523216136815136963847998092728285413799075313422821660572215143545640710237026795737148363244142730376592985 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7140197479615093092478138676547830600967654477091521796590564395896372684717794133519949535156849999563891338382609355436315707349853515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanH0) - ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
      have hInt38 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt40 : ((83634826700144455482700523216136815136963847998092728285413799075313422821660572215143545640710237026795737148363244142730376592985 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7140197479615093092478138676547830600967654477091521796590564395896372684717794133519949535156849999563891338382609355436315707349853515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (328601979604603673422797356066995321253620039502914806590356814355392597658338815819519123630455427180605425791247500371402036456195118139683174735769098045 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanH0) + ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (328601979604603673422797356066995321253620039502914806590356814355392597658338815819519123630455427180605425791247500371402036456195118139683174735769098045) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt43 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt45 : ((95958760211 : Int) * 549755813888 - (47979380105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
      have hBridge46 : (q11EdgeS002G033082TAtanUp - q11EdgeS002G033082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt48 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt49 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt50 : ((328601979604603673422797356066995321253620039502914806590356814355392597658338815819519123630455427180605425791247500371402036456195118139683174735769098045 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanH0) + ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS002G033082TAtanUp - q11EdgeS002G033082TAtanDown)) = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt54 : (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanH0) - ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS002G033082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt58 : (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanH0) + ((q11EdgeS002G033082TAtanDown * q11EdgeS002G033082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS002G033082TAtanUp - q11EdgeS002G033082TAtanDown)) = q11EdgeS002G033082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_64aa1cc22f6dd7ca : q11EdgeS002G033082TAtanShifted.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_57dec894a4873399 : q11EdgeS002G033082TAtanShifted.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS002G033082TAtanShifted_exact : atanS q11EdgeS002G033082TAtanReduced = q11EdgeS002G033082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS002G033082TAtanReduced q11EdgeS002G033082TAtanRatio q11EdgeS002G033082TAtanIndex q11EdgeS002G033082TAtanSeries q11EdgeS002G033082TAtanShifted
    q11EdgeS002G033082TAtanIndex_exact q11EdgeS002G033082TAtanRatio_exact q11EdgeS002G033082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS002G033082TAtanShifted.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64aa1cc22f6dd7ca
      have hBridge3 : q11EdgeS002G033082TAtanShifted.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57dec894a4873399
      have hBridge4 : q11EdgeS002G033082TAtanSeries.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f27252eda172b84
      have hBridge5 : q11EdgeS002G033082TAtanSeries.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3782bcc03a2893d
      have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge10 : ((0 : Rat) + q11EdgeS002G033082TAtanSeries.lo) = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
      have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge15 : ((0 : Rat) + q11EdgeS002G033082TAtanSeries.hi) = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt17 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt18 : (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge19 : ((0 : Rat) + q11EdgeS002G033082TAtanSeries.lo) = q11EdgeS002G033082TAtanShifted.lo := by simpa only [hBridge10, hBridge2] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt21 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
      have hInt22 : (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge23 : ((0 : Rat) + q11EdgeS002G033082TAtanSeries.hi) = q11EdgeS002G033082TAtanShifted.hi := by simpa only [hBridge15, hBridge3] using N3.eq hInt20 hInt21 hInt22
      simp only [q11QIFields082, q11EdgeS002G033082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge19, hBridge23⟩)
private theorem root158SharedFracBridge_81a913a4e8358228 : q11EdgeS002G033082TAtanPositive.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f087460320e579cb : q11EdgeS002G033082TAtanPositive.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082TAtanPositive_exact : atanP q11EdgeS002G033082TAtanMagnitude = q11EdgeS002G033082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082TAtanMagnitude q11EdgeS002G033082TAtanReduced q11EdgeS002G033082TAtanShifted q11EdgeS002G033082TAtanPositive q11EdgeS002G033082TAtanReduced_exact q11EdgeS002G033082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS002G033082TAtanMagnitude = N3.frac (170457) (1953125) := rfl
  have hBridge2 : q11EdgeS002G033082TAtanShifted.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64aa1cc22f6dd7ca
  have hBridge3 : q11EdgeS002G033082TAtanShifted.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_57dec894a4873399
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (170457 : Int) * 1 ≤ (1 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1782668 rfl
  have hBridge8 : q11EdgeS002G033082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082TAtanPositive.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81a913a4e8358228
  have hBridge10 : q11EdgeS002G033082TAtanPositive.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f087460320e579cb
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS002G033082TAtanShifted.lo = q11EdgeS002G033082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS002G033082TAtanShifted.hi = q11EdgeS002G033082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS002G033082TAtanValue_exact : atanI q11LiteralS002G033082T = q11EdgeS002G033082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS002G033082T q11EdgeS002G033082TAtanMagnitude q11EdgeS002G033082TAtanPositive q11EdgeS002G033082TAtanValue q11EdgeS002G033082TAtanMagnitude_exact q11EdgeS002G033082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS002G033082T = N3.frac (170457) (1953125) := rfl
  have hBridge2 : q11EdgeS002G033082TAtanPositive.lo = N3.frac (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81a913a4e8358228
  have hBridge3 : q11EdgeS002G033082TAtanPositive.hi = N3.frac (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f087460320e579cb
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt7 : (0 : Int) * 1953125 ≤ (170457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 170457 rfl
  have hBridge8 : (0 : Rat) ≤ q11LiteralS002G033082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((9009 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt10 : (95716236354 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) ≤ (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 522460822783873466432256329273959682130207725542564050146609956218821510738601375833611313671264292776693174348889608443291564815331277308975057322337370112 rfl
  have hInt11 : (328601979604593777109090609547969146553414344209701865421251565506182523136086103446978104767786368530549698397148104818007038159628483406112787838796441795 : Int) * 1099511627776 < ((95716236354 : Int)+1) * ((9009 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3252256103492778323257193396002179935446717483136088197975626451483971368853041896479141359834536737850166107226174542561129333005069555461256840924406743039 rfl
  have hBridge12 : (rdn q11EdgeS002G033082TAtanPositive.lo) = N3.frac (95716236354) 1099511627776 := root129_rdn_cert (95716236354 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((9009 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((95716236356 : Int)-1) * ((9009 * 2 ^ 507 : Nat) : Int) < (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 533341934776560271879747428247672515996630275374000693807129765959166825902311950856388189983650272974634236799920508598019312773727446669481937322337370111 rfl
  have hInt15 : (328601979608036758467938563832195127093855224469771388703060516149593054817672919090396475738812829241457354400644336409301542347999938795554110790740334397 : Int) * 1099511627776 ≤ (95716236356 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3241374991500091517809702297028467101580294933304651554315106641743626053689331321456364483522150757652225044775143642406401585046673386100749960924406743040 rfl
  have hBridge16 : (rup q11EdgeS002G033082TAtanPositive.hi) = N3.frac (95716236356) 1099511627776 := root129_rup_cert (95716236356 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS002G033082TAtanValue.lo = N3.frac (47858118177) (549755813888) := rfl
  have hBridge18 : q11EdgeS002G033082TAtanValue.hi = N3.frac (23929059089) (274877906944) := rfl
  have hInt19 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95716236354 : Int) * 549755813888 = (47858118177 : Int) * 1099511627776 := rfl
  have hBridge22 : (rdn q11EdgeS002G033082TAtanPositive.lo) = q11EdgeS002G033082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95716236356 : Int) * 274877906944 = (23929059089 : Int) * 1099511627776 := rfl
  have hBridge26 : (rup q11EdgeS002G033082TAtanPositive.hi) = q11EdgeS002G033082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS002G033082T : QI := ⟨((47858118177 : Rat) / 274877906944), ((23929059089 : Rat) / 137438953472)⟩
theorem q11EdgeS002G033082T_exact : smul 2 (atanI q11LiteralS002G033082T) = q11EdgeS002G033082T := by
  exact q11TFromAtan082_exact q11LiteralS002G033082T q11EdgeS002G033082TAtanValue q11EdgeS002G033082T q11EdgeS002G033082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS002G033082TAtanValue.lo = N3.frac (47858118177) (549755813888) := rfl
      have hBridge8 : q11EdgeS002G033082TAtanValue.hi = N3.frac (23929059089) (274877906944) := rfl
      have hBridge9 : q11EdgeS002G033082T.lo = N3.frac (47858118177) (274877906944) := rfl
      have hBridge10 : q11EdgeS002G033082T.hi = N3.frac (23929059089) (137438953472) := rfl
      have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt14 : (2 : Int) * (47858118177 : Int) * (274877906944 : Int) = (47858118177 : Int) * 1 * 549755813888 := rfl
      have hBridge15 : ((2 : Rat) * q11EdgeS002G033082TAtanValue.lo) = N3.frac (47858118177) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt18 : (47858118177 : Int) * 274877906944 = (47858118177 : Int) * 274877906944 := rfl
      have hBridge19 : ((2 : Rat) * q11EdgeS002G033082TAtanValue.lo) = q11EdgeS002G033082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt21 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt23 : (2 : Int) * (23929059089 : Int) * (137438953472 : Int) = (23929059089 : Int) * 1 * 274877906944 := rfl
      have hBridge24 : ((2 : Rat) * q11EdgeS002G033082TAtanValue.hi) = N3.frac (23929059089) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt27 : (23929059089 : Int) * 137438953472 = (23929059089 : Int) * 137438953472 := rfl
      have hBridge28 : ((2 : Rat) * q11EdgeS002G033082TAtanValue.hi) = q11EdgeS002G033082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
