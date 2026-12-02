/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.Edges08_08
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

def q11EdgeS000G032082PE : List EV := [q11EdgeS000G032082P00, q11EdgeS000G032082P01, q11EdgeS000G032082P02, q11EdgeS000G032082P03, q11EdgeS000G032082P04, q11EdgeS000G032082P05, q11EdgeS000G032082P06, q11EdgeS000G032082P07, q11EdgeS000G032082P08]
def q11EdgeS000G032082FE : List EV := [q11EdgeS000G032082F00, q11EdgeS000G032082F01, q11EdgeS000G032082F02, q11EdgeS000G032082F03, q11EdgeS000G032082F04]
theorem q11EdgeS000G032082PE_exact : q11PEdges q11EdgeS000G032082X q11EdgeS000G032082Y = q11EdgeS000G032082PE := by
  change [edge (q11EdgeS000G032082X - pinnedEdge 0) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X - pinnedEdge 1) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X - pinnedEdge 2) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X - pinnedEdge 3) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X - pinnedEdge 4) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X - pinnedEdge 5) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X - pinnedEdge 6) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X - pinnedEdge 7) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X - pinnedEdge 8) q11EdgeS000G032082Y] = q11EdgeS000G032082PE
  rw [q11EdgeS000G032082P00_exact, q11EdgeS000G032082P01_exact, q11EdgeS000G032082P02_exact, q11EdgeS000G032082P03_exact, q11EdgeS000G032082P04_exact, q11EdgeS000G032082P05_exact, q11EdgeS000G032082P06_exact, q11EdgeS000G032082P07_exact, q11EdgeS000G032082P08_exact]
  rfl
theorem q11EdgeS000G032082FE_exact : q11FEdges q11EdgeS000G032082X q11EdgeS000G032082Y = q11EdgeS000G032082FE := by
  change [edge (q11EdgeS000G032082X + frequencyEdge 0) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X + frequencyEdge 1) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X + frequencyEdge 2) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X + frequencyEdge 3) q11EdgeS000G032082Y, edge (q11EdgeS000G032082X + frequencyEdge 4) q11EdgeS000G032082Y] = q11EdgeS000G032082FE
  rw [q11EdgeS000G032082F00_exact, q11EdgeS000G032082F01_exact, q11EdgeS000G032082F02_exact, q11EdgeS000G032082F03_exact, q11EdgeS000G032082F04_exact]
  rfl
def q11EdgeS000G032082W : QI := ⟨((-12896596727475076054020551033300470533855954527 : Rat) / 1921193514578403655680000000000000000000000000), ((-25793193406436587216544686332962893077305410951 : Rat) / 3842387029156807311360000000000000000000000000)⟩
def q11EdgeS000G032082D : QI := ⟨((389953456755908135863191875702705698783 : Rat) / 7869208635713141373665280000000000000000), ((389953478056895765416587790142749228607 : Rat) / 7869208635713141373665280000000000000000)⟩
theorem q11EdgeS000G032082WCore_exact : q11WIcore q11EdgeS000G032082X q11EdgeS000G032082PE q11EdgeS000G032082FE q11EdgeS000G032082E0 q11EdgeS000G032082E2 q11LiteralS000G032082FS48 = q11EdgeS000G032082W := by
  exact q11WICore082_exact q11EdgeS000G032082X q11EdgeS000G032082PE q11EdgeS000G032082FE q11EdgeS000G032082E0 q11EdgeS000G032082E2 q11LiteralS000G032082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS000G032082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS000G032082X = (Li2Lean.P0.Q11Data.N3.frac (5737082081673448) (2385667853775625)) := by unfold q11EdgeS000G032082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS000G032082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-452649001095) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-452649001091) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS000G032082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-277073342675) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-554146685347) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS000G032082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-40448871599) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (-161795486395) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS000G032082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-731199646823) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-731199646817) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS000G032082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-402783362345) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-805566723429) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS000G032082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-869554538705) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-434777269351) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS000G032082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-461157737595) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-230578868797) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS000G032082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-240712805505) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-962851222017) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS000G032082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-989968684171) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-494984341087) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS000G032082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (309904943245) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (19369058953) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS000G032082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1653195288231) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (413298822059) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS000G032082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3281161512415) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (820290378131) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS000G032082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5134845531617) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (641855691453) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS000G032082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3587809073889) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (7175618148003) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS000G032082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-226175600175) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-226175599915) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS000G032082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-753468441123) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-753468440425) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS000G032082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (702398994247) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (702398994319) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS000G032082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0033 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0035 : ((-452649001095 : Int) * (549755813888) - (-494984341087) * (1099511627776)) * (1099511627776) = (537319681079) * (1099511627776) * (549755813888) := rfl
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (-452649001095) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-494984341087) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (537319681079) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0039 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0040 : ((-452649001091 : Int) * (1099511627776) - (-989968684171) * (1099511627776)) * (137438953472) = (67164960385) * (1099511627776) * (1099511627776) := rfl
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (-452649001091) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-989968684171) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (67164960385) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (537319681079) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (67164960385) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0045 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0046 : ((-226175600175 : Int) * (1099511627776) - (-753468440425) * (1099511627776)) * (549755813888) = (263646420125) * (1099511627776) * (1099511627776) := rfl
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-226175600175) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-753468440425) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (263646420125) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0050 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0051 : ((-226175599915 : Int) * (1099511627776) - (-753468441123) * (1099511627776)) * (137438953472) = (65911605151) * (1099511627776) * (1099511627776) := rfl
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-226175599915) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-753468441123) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (65911605151) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082E0.g q11EdgeS000G032082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (263646420125) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (65911605151) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0055 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0057 : ((537319681079 : Int) * (549755813888) + (263646420125) * (1099511627776)) * (1099511627776) = (1064612521329) * (1099511627776) * (549755813888) := rfl
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (537319681079) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (263646420125) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1064612521329) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0060 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0061 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0062 : ((67164960385 : Int) * (137438953472) + (65911605151) * (137438953472)) * (4294967296) = (4158642673) * (137438953472) * (137438953472) := rfl
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (67164960385) (137438953472)) + (Li2Lean.P0.Q11Data.N3.frac (65911605151) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (4158642673) (4294967296)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082E0.g q11EdgeS000G032082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1064612521329) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4158642673) (4294967296))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0067 : (156347128465039360000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0068 : ((5737082081673448 : Int) * (1257187716482548928405104471)) * (156347128465039360000000000000000000000000) = (901573640191498794956052047530455618348251) * (2385667853775625) * (524288000000000000000000000) := rfl
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (5737082081673448) (2385667853775625)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (901573640191498794956052047530455618348251) (156347128465039360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0072 : (19543391058129920000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0073 : ((5737082081673448 : Int) * (157148464642155793327314923)) * (19543391058129920000000000000000000000000) = (112696705082625674790601043411486042908063) * (2385667853775625) * (65536000000000000000000000) := rfl
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (5737082081673448) (2385667853775625)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (112696705082625674790601043411486042908063) (19543391058129920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0076 : (0 : Int) < (2385667853775625) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385667853775624 rfl
      have hN3W0077 : (0 : Int) * (2385667853775625) ≤ (5737082081673448) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5737082081673448 rfl
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5737082081673448) (2385667853775625)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (901573640191498794956052047530455618348251) (156347128465039360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (112696705082625674790601043411486042908063) (19543391058129920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0109 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0110 : ((309904943245 : Int) * (1099511627776) - (-226175599915) * (1099511627776)) * (137438953472) = (67010067895) * (1099511627776) * (1099511627776) := rfl
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (309904943245) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-226175599915) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (67010067895) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0115 : ((19369058953 : Int) * (1099511627776) - (-226175600175) * (68719476736)) * (1099511627776) = (536080543423) * (68719476736) * (1099511627776) := rfl
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (19369058953) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-226175600175) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (536080543423) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (67010067895) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (536080543423) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (156347128465039360000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0119 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0120 : (78173564232519680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0121 : ((901573640191498794956052047530455618348251 : Int) * (137438953472) + (67010067895) * (156347128465039360000000000000000000000000)) * (78173564232519680000000000000000000000000) = (488901311762644206091340503354690089447563) * (156347128465039360000000000000000000000000) * (137438953472) := rfl
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (901573640191498794956052047530455618348251) (156347128465039360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (67010067895) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (488901311762644206091340503354690089447563) (78173564232519680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (19543391058129920000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0125 : (1250777027720314880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0126 : ((112696705082625674790601043411486042908063 : Int) * (1099511627776) + (536080543423) * (19543391058129920000000000000000000000000)) * (1250777027720314880000000000000000000000000) = (7822420992257542370401769722041619197287907) * (19543391058129920000000000000000000000000) * (1099511627776) := rfl
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (112696705082625674790601043411486042908063) (19543391058129920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (536080543423) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7822420992257542370401769722041619197287907) (1250777027720314880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (488901311762644206091340503354690089447563) (78173564232519680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (7822420992257542370401769722041619197287907) (1250777027720314880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (78173564232519680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0131 : (78173564232519680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0132 : ((488901311762644206091340503354690089447563 : Int) * (2000000000000000000000) + (1693147180559945309417) * (78173564232519680000000000000000000000000)) * (78173564232519680000000000000000000000000) = (555080986699950446640795681530261002727563) * (78173564232519680000000000000000000000000) * (2000000000000000000000) := rfl
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (488901311762644206091340503354690089447563) (78173564232519680000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (555080986699950446640795681530261002727563) (78173564232519680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (1250777027720314880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0136 : (1250777027720314880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0137 : ((7822420992257542370401769722041619197287907 : Int) * (1000000000000000000000) + (846573590279972654709) * (1250777027720314880000000000000000000000000)) * (1250777027720314880000000000000000000000000) = (8881295791254442219193677961364613967207907) * (1250777027720314880000000000000000000000000) * (1000000000000000000000) := rfl
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (7822420992257542370401769722041619197287907) (1250777027720314880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8881295791254442219193677961364613967207907) (1250777027720314880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (555080986699950446640795681530261002727563) (78173564232519680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8881295791254442219193677961364613967207907) (1250777027720314880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0168 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0169 : ((-452649001095 : Int) * (1099511627776) - (-554146685347) * (1099511627776)) * (274877906944) = (25374421063) * (1099511627776) * (1099511627776) := rfl
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (-452649001095) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-554146685347) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25374421063) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0172 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0174 : ((-452649001091 : Int) * (549755813888) - (-277073342675) * (1099511627776)) * (1099511627776) = (101497684259) * (1099511627776) * (549755813888) := rfl
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (-452649001091) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-277073342675) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (101497684259) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25374421063) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (101497684259) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0178 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0179 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0180 : ((7 : Int) * (25374421063)) * (25769803776000000000000) = (177620947441) * (93750000000) * (274877906944) := rfl
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (25374421063) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0185 : ((7 : Int) * (101497684259)) * (103079215104000000000000) = (710483789813) * (93750000000) * (1099511627776) := rfl
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (101497684259) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0188 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7 rfl
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0219 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0220 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0221 : ((-277073342675 : Int) * (274877906944) - (-161795486395) * (549755813888)) * (549755813888) = (46517630115) * (549755813888) * (274877906944) := rfl
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (-277073342675) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-161795486395) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (46517630115) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0224 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0226 : ((-554146685347 : Int) * (68719476736) - (-40448871599) * (1099511627776)) * (1099511627776) = (93035260237) * (1099511627776) * (68719476736) := rfl
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (-554146685347) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-40448871599) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (93035260237) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (46517630115) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (93035260237) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0230 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0231 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0232 : ((0 : Int) * (46517630115)) * (1) = (0) * (1) * (549755813888) := rfl
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (46517630115) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0236 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0237 : ((0 : Int) * (93035260237)) * (1) = (0) * (1) * (1099511627776) := rfl
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (93035260237) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0240 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0273 : ((-40448871599 : Int) * (1099511627776) - (-731199646817) * (68719476736)) * (1099511627776) = (84017701233) * (68719476736) * (1099511627776) := rfl
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (-40448871599) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-731199646817) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (84017701233) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0278 : ((-161795486395 : Int) * (1099511627776) - (-731199646823) * (274877906944)) * (1099511627776) = (84017701243) * (274877906944) * (1099511627776) := rfl
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (-161795486395) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-731199646823) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (84017701243) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (84017701233) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (84017701243) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0283 : (5497558138880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0284 : ((4308106253 : Int) * (84017701233)) * (5497558138880000000000) = (120652394681524369983) * (15000000000) * (1099511627776) := rfl
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (84017701233) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (120652394681524369983) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0289 : ((4308106253 : Int) * (84017701243)) * (16492674416640000000000) = (361957184087654172479) * (15000000000) * (1099511627776) := rfl
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (84017701243) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (361957184087654172479) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0292 : (0 : Int) < (15000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14999999999 rfl
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308106253 rfl
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (120652394681524369983) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (361957184087654172479) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0324 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0325 : ((-731199646823 : Int) * (1099511627776) - (-805566723429) * (1099511627776)) * (549755813888) = (37183538303) * (1099511627776) * (1099511627776) := rfl
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (-731199646823) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-805566723429) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (37183538303) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0328 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0330 : ((-731199646817 : Int) * (549755813888) - (-402783362345) * (1099511627776)) * (1099511627776) = (74367077873) * (1099511627776) * (549755813888) := rfl
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (-731199646817) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-402783362345) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (74367077873) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37183538303) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (74367077873) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0334 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0335 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0336 : ((206939134529 : Int) * (37183538303)) * (206158430208000000000000) = (7694729235148741364287) * (375000000000) * (549755813888) := rfl
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (37183538303) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (7694729235148741364287) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0341 : ((206939134529 : Int) * (74367077873)) * (412316860416000000000000) = (15389458732489366176817) * (375000000000) * (1099511627776) := rfl
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (74367077873) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (15389458732489366176817) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0344 : (0 : Int) < (375000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374999999999 rfl
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206939134529 rfl
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7694729235148741364287) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (15389458732489366176817) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0375 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0376 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0377 : ((-402783362345 : Int) * (549755813888) - (-434777269351) * (549755813888)) * (274877906944) = (15996953503) * (549755813888) * (549755813888) := rfl
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (-402783362345) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-434777269351) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (15996953503) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0381 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0382 : ((-805566723429 : Int) * (1099511627776) - (-869554538705) * (1099511627776)) * (274877906944) = (15996953819) * (1099511627776) * (1099511627776) := rfl
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (-805566723429) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-869554538705) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (15996953819) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15996953503) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (15996953819) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0386 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0387 : (2061584302080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0388 : ((5217083837 : Int) * (15996953503)) * (2061584302080000000000) = (83457447561741831011) * (7500000000) * (274877906944) := rfl
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (15996953503) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (83457447561741831011) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0391 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0392 : (2061584302080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0393 : ((5217083837 : Int) * (15996953819)) * (2061584302080000000000) = (83457449210340323503) * (7500000000) * (274877906944) := rfl
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (15996953819) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (83457449210340323503) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0396 : (0 : Int) < (7500000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7499999999 rfl
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5217083837 rfl
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (83457447561741831011) (2061584302080000000000)), (Li2Lean.P0.Q11Data.N3.frac (83457449210340323503) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0426 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0427 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0429 : ((-869554538705 : Int) * (274877906944) - (-230578868797) * (1099511627776)) * (1099511627776) = (52760936483) * (1099511627776) * (274877906944) := rfl
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-869554538705) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-230578868797) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (52760936483) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0432 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0433 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0434 : ((-434777269351 : Int) * (549755813888) - (-461157737595) * (549755813888)) * (137438953472) = (6595117061) * (549755813888) * (549755813888) := rfl
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-434777269351) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-461157737595) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (6595117061) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (52760936483) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6595117061) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0440 : ((80414701531 : Int) * (52760936483)) * (103079215104000000000000) = (4242754959776493855473) * (93750000000) * (1099511627776) := rfl
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (52760936483) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4242754959776493855473) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0443 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0444 : (12884901888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0445 : ((80414701531 : Int) * (6595117061)) * (12884901888000000000000) = (530344370022320920391) * (93750000000) * (137438953472) := rfl
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6595117061) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (530344370022320920391) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0448 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80414701531 rfl
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4242754959776493855473) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (530344370022320920391) (12884901888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0481 : ((-461157737595 : Int) * (1099511627776) - (-962851222017) * (549755813888)) * (1099511627776) = (40535746827) * (549755813888) * (1099511627776) := rfl
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-461157737595) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-962851222017) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (40535746827) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0484 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0485 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0486 : ((-230578868797 : Int) * (274877906944) - (-240712805505) * (274877906944)) * (68719476736) = (2533484177) * (274877906944) * (274877906944) := rfl
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-230578868797) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-240712805505) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (2533484177) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (40535746827) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2533484177) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0491 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0492 : ((93749999999 : Int) * (40535746827)) * (34359738368000000000000) = (1266742088330238084391) * (93750000000) * (1099511627776) := rfl
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (40535746827) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1266742088330238084391) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0495 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0496 : (6442450944000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0497 : ((93749999999 : Int) * (2533484177)) * (6442450944000000000000) = (237514141591216515823) * (93750000000) * (68719476736) := rfl
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2533484177) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (237514141591216515823) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0500 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1266742088330238084391) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (237514141591216515823) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0531 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0532 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0533 : ((-240712805505 : Int) * (549755813888) - (-494984341087) * (274877906944)) * (549755813888) = (13558730077) * (274877906944) * (549755813888) := rfl
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-240712805505) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-494984341087) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (13558730077) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0537 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0538 : ((-962851222017 : Int) * (1099511627776) - (-989968684171) * (1099511627776)) * (549755813888) = (13558731077) * (1099511627776) * (1099511627776) := rfl
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-962851222017) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-989968684171) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (13558731077) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13558730077) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (13558731077) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0542 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0543 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0544 : ((93749999999 : Int) * (13558730077)) * (51539607552000000000000) = (1271130944705191269923) * (93750000000) * (549755813888) := rfl
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (13558730077) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1271130944705191269923) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0547 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0549 : ((93749999999 : Int) * (13558731077)) * (51539607552000000000000) = (1271131038455191268923) * (93750000000) * (549755813888) := rfl
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (13558731077) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1271131038455191268923) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0552 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1271130944705191269923) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1271131038455191268923) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0577 : ((1653195288231 : Int) * (68719476736) - (19369058953) * (1099511627776)) * (1099511627776) = (1343290344983) * (1099511627776) * (68719476736) := rfl
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1653195288231) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (19369058953) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (1343290344983) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0582 : ((413298822059 : Int) * (1099511627776) - (309904943245) * (274877906944)) * (1099511627776) = (1343290344991) * (274877906944) * (1099511627776) := rfl
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (413298822059) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (309904943245) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1343290344991) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1343290344983) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1343290344991) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0587 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0588 : ((145909140791 : Int) * (1343290344983)) * (206158430208000000000000) = (195998340069315507501553) * (187500000000) * (1099511627776) := rfl
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1343290344983) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (195998340069315507501553) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0593 : ((145909140791 : Int) * (1343290344991)) * (206158430208000000000000) = (195998340070482780627881) * (187500000000) * (1099511627776) := rfl
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1343290344991) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (195998340070482780627881) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0596 : (0 : Int) < (187500000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187499999999 rfl
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145909140791 rfl
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (195998340069315507501553) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (195998340070482780627881) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((3281161512415 : Int) * (274877906944) - (413298822059) * (1099511627776)) * (1099511627776) = (1627966224179) * (1099511627776) * (274877906944) := rfl
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (3281161512415) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (413298822059) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1627966224179) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0626 : ((820290378131 : Int) * (1099511627776) - (1653195288231) * (274877906944)) * (1099511627776) = (1627966224293) * (274877906944) * (1099511627776) := rfl
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (820290378131) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1653195288231) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1627966224293) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1627966224179) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1627966224293) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0631 : (329853488332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0632 : ((65207867581 : Int) * (1627966224179)) * (329853488332800000000000) = (106156205972604792440999) * (300000000000) * (1099511627776) := rfl
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1627966224179) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (106156205972604792440999) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0637 : ((65207867581 : Int) * (1627966224293)) * (329853488332800000000000) = (106156205980038489345233) * (300000000000) * (1099511627776) := rfl
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1627966224293) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (106156205980038489345233) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0640 : (0 : Int) < (300000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299999999999 rfl
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65207867581 rfl
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (106156205972604792440999) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (106156205980038489345233) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0663 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0665 : ((5134845531617 : Int) * (274877906944) - (820290378131) * (1099511627776)) * (1099511627776) = (1853684019093) * (1099511627776) * (274877906944) := rfl
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (5134845531617) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (820290378131) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1853684019093) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0670 : ((641855691453 : Int) * (1099511627776) - (3281161512415) * (137438953472)) * (1099511627776) = (1853684019209) * (137438953472) * (1099511627776) := rfl
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (641855691453) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (3281161512415) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1853684019209) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F03.g q11EdgeS000G032082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1853684019093) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1853684019209) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0676 : ((2229178589 : Int) * (1853684019093)) * (549755813888000000000000) = (4132192726133582799777) * (500000000000) * (1099511627776) := rfl
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1853684019093) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4132192726133582799777) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0681 : ((2229178589 : Int) * (1853684019209)) * (549755813888000000000000) = (4132192726392167516101) * (500000000000) * (1099511627776) := rfl
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1853684019209) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4132192726392167516101) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0684 : (0 : Int) < (500000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499999999999 rfl
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2229178589 rfl
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F03.g q11EdgeS000G032082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4132192726133582799777) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4132192726392167516101) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0707 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0708 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0709 : ((3587809073889 : Int) * (137438953472) - (641855691453) * (549755813888)) * (549755813888) = (1020386308077) * (549755813888) * (137438953472) := rfl
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3587809073889) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (641855691453) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1020386308077) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0713 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0714 : ((7175618148003 : Int) * (1099511627776) - (5134845531617) * (1099511627776)) * (549755813888) = (1020386308193) * (1099511627776) * (1099511627776) := rfl
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (7175618148003) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5134845531617) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1020386308193) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F04.g q11EdgeS000G032082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1020386308077) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1020386308193) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0718 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0719 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0720 : ((0 : Int) * (1020386308077)) * (1) = (0) * (1) * (549755813888) := rfl
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1020386308077) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0723 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0724 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0725 : ((0 : Int) * (1020386308193)) * (1) = (0) * (1) * (549755813888) := rfl
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1020386308193) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0728 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F04.g q11EdgeS000G032082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0733 : (1250777027720314880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0734 : (625388513860157440000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0735 : ((1064612521329 : Int) * (1250777027720314880000000000000000000000000) - (8881295791254442219193677961364613967207907) * (1099511627776)) * (625388513860157440000000000000000000000000) = (-3835109558667951532691396355398112037314891) * (1099511627776) * (1250777027720314880000000000000000000000000) := rfl
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (1064612521329) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (8881295791254442219193677961364613967207907) (1250777027720314880000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3835109558667951532691396355398112037314891) (625388513860157440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0738 : (78173564232519680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0739 : (78173564232519680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0740 : ((4158642673 : Int) * (78173564232519680000000000000000000000000) - (555080986699950446640795681530261002727563) * (4294967296)) * (78173564232519680000000000000000000000000) = (-479388694369661458205083820873522721477563) * (4294967296) * (78173564232519680000000000000000000000000) := rfl
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (4158642673) (4294967296)) - (Li2Lean.P0.Q11Data.N3.frac (555080986699950446640795681530261002727563) (78173564232519680000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-479388694369661458205083820873522721477563) (78173564232519680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082E0.g q11EdgeS000G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3835109558667951532691396355398112037314891) (625388513860157440000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-479388694369661458205083820873522721477563) (78173564232519680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0746 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0747 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0748 : ((0 : Int) * (25769803776000000000000) + (177620947441) * (1)) * (25769803776000000000000) = (177620947441) * (1) * (25769803776000000000000) := rfl
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (710483789813) * (1)) * (103079215104000000000000) = (710483789813) * (1) * (103079215104000000000000) := rfl
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0757 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0758 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0759 : ((177620947441 : Int) * (1) + (0) * (25769803776000000000000)) * (25769803776000000000000) = (177620947441) * (25769803776000000000000) * (1) := rfl
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0762 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0764 : ((710483789813 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (710483789813) * (103079215104000000000000) * (1) := rfl
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0768 : (5497558138880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0770 : ((177620947441 : Int) * (5497558138880000000000) + (120652394681524369983) * (25769803776000000000000)) * (412316860416000000000000) = (9048929603956262907781) * (25769803776000000000000) * (5497558138880000000000) := rfl
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (177620947441) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (120652394681524369983) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9048929603956262907781) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0774 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0775 : ((710483789813 : Int) * (16492674416640000000000) + (361957184087654172479) * (103079215104000000000000)) * (412316860416000000000000) = (9048929605033289471227) * (103079215104000000000000) * (16492674416640000000000) := rfl
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (710483789813) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (361957184087654172479) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9048929605033289471227) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9048929603956262907781) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9048929605033289471227) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0779 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0780 : (27487790694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0781 : ((9048929603956262907781 : Int) * (206158430208000000000000) + (7694729235148741364287) * (412316860416000000000000)) * (27487790694400000000000) = (1629225871616916375757) * (412316860416000000000000) * (206158430208000000000000) := rfl
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (9048929603956262907781) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (7694729235148741364287) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1629225871616916375757) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0785 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0786 : ((9048929605033289471227 : Int) * (412316860416000000000000) + (15389458732489366176817) * (412316860416000000000000)) * (103079215104000000000000) = (6109597084380663912011) * (412316860416000000000000) * (412316860416000000000000) := rfl
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (9048929605033289471227) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (15389458732489366176817) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6109597084380663912011) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1629225871616916375757) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (6109597084380663912011) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (27487790694400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0790 : (2061584302080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0791 : (82463372083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0792 : ((1629225871616916375757 : Int) * (2061584302080000000000) + (83457447561741831011) * (27487790694400000000000)) * (82463372083200000000000) = (8225975517320422367711) * (27487790694400000000000) * (2061584302080000000000) := rfl
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (1629225871616916375757) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (83457447561741831011) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8225975517320422367711) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0795 : (2061584302080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0796 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0797 : ((6109597084380663912011 : Int) * (2061584302080000000000) + (83457449210340323503) * (103079215104000000000000)) * (103079215104000000000000) = (10282469544897680087161) * (103079215104000000000000) * (2061584302080000000000) := rfl
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (6109597084380663912011) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (83457449210340323503) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10282469544897680087161) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8225975517320422367711) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (10282469544897680087161) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (82463372083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0802 : (137438953472000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0803 : ((8225975517320422367711 : Int) * (103079215104000000000000) + (4242754959776493855473) * (82463372083200000000000)) * (137438953472000000000000) = (19366965808569362420149) * (82463372083200000000000) * (103079215104000000000000) := rfl
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (8225975517320422367711) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (4242754959776493855473) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19366965808569362420149) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0806 : (12884901888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0807 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0808 : ((10282469544897680087161 : Int) * (12884901888000000000000) + (530344370022320920391) * (103079215104000000000000)) * (103079215104000000000000) = (14525224505076247450289) * (103079215104000000000000) * (12884901888000000000000) := rfl
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (10282469544897680087161) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (530344370022320920391) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14525224505076247450289) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19366965808569362420149) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14525224505076247450289) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (137438953472000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0812 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0813 : (137438953472000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0814 : ((19366965808569362420149 : Int) * (34359738368000000000000) + (1266742088330238084391) * (137438953472000000000000)) * (137438953472000000000000) = (24433934161890314757713) * (137438953472000000000000) * (34359738368000000000000) := rfl
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (19366965808569362420149) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1266742088330238084391) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24433934161890314757713) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0817 : (6442450944000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0818 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0819 : ((14525224505076247450289 : Int) * (6442450944000000000000) + (237514141591216515823) * (103079215104000000000000)) * (34359738368000000000000) = (6108483590178570567819) * (103079215104000000000000) * (6442450944000000000000) := rfl
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (14525224505076247450289) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (237514141591216515823) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6108483590178570567819) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24433934161890314757713) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6108483590178570567819) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (137438953472000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0823 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0825 : ((24433934161890314757713 : Int) * (51539607552000000000000) + (1271130944705191269923) * (137438953472000000000000)) * (412316860416000000000000) = (83470850043312474432523) * (137438953472000000000000) * (51539607552000000000000) := rfl
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (24433934161890314757713) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1271130944705191269923) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (83470850043312474432523) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0829 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0830 : ((6108483590178570567819 : Int) * (51539607552000000000000) + (1271131038455191268923) * (34359738368000000000000)) * (103079215104000000000000) = (20867712847446094241303) * (34359738368000000000000) * (51539607552000000000000) := rfl
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (6108483590178570567819) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1271131038455191268923) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20867712847446094241303) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (83470850043312474432523) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20867712847446094241303) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0836 : ((2 : Int) * (83470850043312474432523)) * (206158430208000000000000) = (83470850043312474432523) * (1) * (412316860416000000000000) := rfl
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (83470850043312474432523) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (83470850043312474432523) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0839 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0840 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0841 : ((2 : Int) * (20867712847446094241303)) * (51539607552000000000000) = (20867712847446094241303) * (1) * (103079215104000000000000) := rfl
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20867712847446094241303) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20867712847446094241303) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0844 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (83470850043312474432523) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20867712847446094241303) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (625388513860157440000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0849 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0850 : (240149189322300456960000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0851 : ((-3835109558667951532691396355398112037314891 : Int) * (51539607552000000000000) - (20867712847446094241303) * (625388513860157440000000000000000000000000)) * (240149189322300456960000000000000000000000000) = (-1569915335610471435348780123868128224233215019) * (625388513860157440000000000000000000000000) * (51539607552000000000000) := rfl
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-3835109558667951532691396355398112037314891) (625388513860157440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20867712847446094241303) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1569915335610471435348780123868128224233215019) (240149189322300456960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (78173564232519680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0855 : (960596757289201827840000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0856 : ((-479388694369661458205083820873522721477563 : Int) * (206158430208000000000000) - (83470850043312474432523) * (78173564232519680000000000000000000000000)) * (960596757289201827840000000000000000000000000) = (-6279661330468416220987348851762684412209653519) * (78173564232519680000000000000000000000000) * (206158430208000000000000) := rfl
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-479388694369661458205083820873522721477563) (78173564232519680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (83470850043312474432523) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6279661330468416220987348851762684412209653519) (960596757289201827840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082E0.g q11EdgeS000G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1569915335610471435348780123868128224233215019) (240149189322300456960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6279661330468416220987348851762684412209653519) (960596757289201827840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0862 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0863 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0864 : ((0 : Int) * (206158430208000000000000) + (195998340069315507501553) * (1)) * (206158430208000000000000) = (195998340069315507501553) * (1) * (206158430208000000000000) := rfl
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (195998340069315507501553) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (195998340069315507501553) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (195998340070482780627881) * (1)) * (206158430208000000000000) = (195998340070482780627881) * (1) * (206158430208000000000000) := rfl
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (195998340070482780627881) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (195998340070482780627881) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (195998340069315507501553) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (195998340070482780627881) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0873 : (329853488332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0874 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0875 : ((195998340069315507501553 : Int) * (329853488332800000000000) + (106156205972604792440999) * (206158430208000000000000)) * (549755813888000000000000) = (699589250139182674072473) * (206158430208000000000000) * (329853488332800000000000) := rfl
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (195998340069315507501553) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (106156205972604792440999) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (699589250139182674072473) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0879 : (1649267441664000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0880 : ((195998340070482780627881 : Int) * (329853488332800000000000) + (106156205980038489345233) * (206158430208000000000000)) * (1649267441664000000000000) = (2098767750464054691749213) * (206158430208000000000000) * (329853488332800000000000) := rfl
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (195998340070482780627881) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (106156205980038489345233) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2098767750464054691749213) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (699589250139182674072473) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2098767750464054691749213) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0885 : (2199023255552000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0886 : ((699589250139182674072473 : Int) * (549755813888000000000000) + (4132192726133582799777) * (549755813888000000000000)) * (2199023255552000000000) = (2814885771461265027489) * (549755813888000000000000) * (549755813888000000000000) := rfl
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (699589250139182674072473) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (4132192726133582799777) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2814885771461265027489) (2199023255552000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0890 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0891 : ((2098767750464054691749213 : Int) * (549755813888000000000000) + (4132192726392167516101) * (1649267441664000000000000)) * (412316860416000000000000) = (527791082160807798574379) * (1649267441664000000000000) * (549755813888000000000000) := rfl
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (2098767750464054691749213) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (4132192726392167516101) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (527791082160807798574379) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F03.g q11EdgeS000G032082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2814885771461265027489) (2199023255552000000000)), (Li2Lean.P0.Q11Data.N3.frac (527791082160807798574379) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (2199023255552000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0895 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0896 : (2199023255552000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0897 : ((2814885771461265027489 : Int) * (1) + (0) * (2199023255552000000000)) * (2199023255552000000000) = (2814885771461265027489) * (2199023255552000000000) * (1) := rfl
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (2814885771461265027489) (2199023255552000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2814885771461265027489) (2199023255552000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0900 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0901 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0902 : ((527791082160807798574379 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (527791082160807798574379) * (412316860416000000000000) * (1) := rfl
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (527791082160807798574379) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (527791082160807798574379) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F03.g q11EdgeS000G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F04.g q11EdgeS000G032082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2814885771461265027489) (2199023255552000000000)), (Li2Lean.P0.Q11Data.N3.frac (527791082160807798574379) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (240149189322300456960000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0906 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0907 : (640397838192801218560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0908 : ((-1569915335610471435348780123868128224233215019 : Int) * (412316860416000000000000) - (527791082160807798574379) * (240149189322300456960000000000000000000000000)) * (640397838192801218560000000000000000000000000) = (-5006189734948554621653759860593354764540526509) * (240149189322300456960000000000000000000000000) * (412316860416000000000000) := rfl
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-1569915335610471435348780123868128224233215019) (240149189322300456960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (527791082160807798574379) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5006189734948554621653759860593354764540526509) (640397838192801218560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (960596757289201827840000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0911 : (2199023255552000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0912 : (3842387029156807311360000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0913 : ((-6279661330468416220987348851762684412209653519 : Int) * (2199023255552000000000) - (2814885771461265027489) * (960596757289201827840000000000000000000000000)) * (3842387029156807311360000000000000000000000000) = (-30037138361687293243776040156608712960117910951) * (960596757289201827840000000000000000000000000) * (2199023255552000000000) := rfl
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-6279661330468416220987348851762684412209653519) (960596757289201827840000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (2814885771461265027489) (2199023255552000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-30037138361687293243776040156608712960117910951) (3842387029156807311360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082E0.g q11EdgeS000G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F03.g q11EdgeS000G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F04.g q11EdgeS000G032082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5006189734948554621653759860593354764540526509) (640397838192801218560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-30037138361687293243776040156608712960117910951) (3842387029156807311360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (702398994319) * (51539607552000000000000)) * (51539607552000000000000) = (-28462939288277666685829) * (51539607552000000000000) * (1099511627776) := rfl
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (702398994319) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-28462939288277666685829) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (702398994247) * (103079215104000000000000)) * (103079215104000000000000) = (-56925878569720780545961) * (103079215104000000000000) * (1099511627776) := rfl
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (702398994247) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-56925878569720780545961) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS000G032082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-28462939288277666685829) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-56925878569720780545961) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0930 : ((2 : Int) * (-28462939288277666685829)) * (25769803776000000000000) = (-28462939288277666685829) * (1) * (51539607552000000000000) := rfl
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-28462939288277666685829) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-28462939288277666685829) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0935 : ((2 : Int) * (-56925878569720780545961)) * (51539607552000000000000) = (-56925878569720780545961) * (1) * (103079215104000000000000) := rfl
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-56925878569720780545961) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-56925878569720780545961) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0938 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS000G032082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-28462939288277666685829) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-56925878569720780545961) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (640397838192801218560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0944 : (1921193514578403655680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0945 : ((-5006189734948554621653759860593354764540526509 : Int) * (51539607552000000000000) - (-56925878569720780545961) * (640397838192801218560000000000000000000000000)) * (1921193514578403655680000000000000000000000000) = (-12896596727475076054020551033300470533855954527) * (640397838192801218560000000000000000000000000) * (51539607552000000000000) := rfl
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-5006189734948554621653759860593354764540526509) (640397838192801218560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-56925878569720780545961) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-12896596727475076054020551033300470533855954527) (1921193514578403655680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (3842387029156807311360000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0949 : (3842387029156807311360000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0950 : ((-30037138361687293243776040156608712960117910951 : Int) * (25769803776000000000000) - (-28462939288277666685829) * (3842387029156807311360000000000000000000000000)) * (3842387029156807311360000000000000000000000000) = (-25793193406436587216544686332962893077305410951) * (3842387029156807311360000000000000000000000000) * (25769803776000000000000) := rfl
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-30037138361687293243776040156608712960117910951) (3842387029156807311360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-28462939288277666685829) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-25793193406436587216544686332962893077305410951) (3842387029156807311360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082E0.g q11EdgeS000G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F03.g q11EdgeS000G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F04.g q11EdgeS000G032082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS000G032082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12896596727475076054020551033300470533855954527) (1921193514578403655680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-25793193406436587216544686332962893077305410951) (3842387029156807311360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS000G032082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-12896596727475076054020551033300470533855954527) (1921193514578403655680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-25793193406436587216544686332962893077305410951) (3842387029156807311360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS000G032082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082E0.g q11EdgeS000G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F03.g q11EdgeS000G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F04.g q11EdgeS000G032082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS000G032082FS48.v))) q11EdgeS000G032082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082E0.g q11EdgeS000G032082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS000G032082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F00.g q11EdgeS000G032082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P00.g q11EdgeS000G032082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P01.g q11EdgeS000G032082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P02.g q11EdgeS000G032082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P03.g q11EdgeS000G032082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P04.g q11EdgeS000G032082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P05.g q11EdgeS000G032082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P06.g q11EdgeS000G032082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082P07.g q11EdgeS000G032082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F01.g q11EdgeS000G032082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F02.g q11EdgeS000G032082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F03.g q11EdgeS000G032082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS000G032082F04.g q11EdgeS000G032082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS000G032082FS48.v))) = q11EdgeS000G032082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS000G032082DCore_exact : q11DIcore q11EdgeS000G032082Xp q11EdgeS000G032082Yp q11EdgeS000G032082PE q11EdgeS000G032082FE q11EdgeS000G032082E0 q11EdgeS000G032082E2 q11LiteralS000G032082FS48 = q11EdgeS000G032082D := by
  refine q11DICore082_exact q11EdgeS000G032082Xp q11EdgeS000G032082Yp q11EdgeS000G032082PE q11EdgeS000G032082FE q11EdgeS000G032082E0 q11EdgeS000G032082E2 q11LiteralS000G032082FS48 q11EdgeGlobals082L11 q11EdgeS000G032082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS000G032082Xp = N3.frac (-243156628125) (3817068566041) := rfl
  have hBridge6 : q11EdgeS000G032082Yp = N3.frac (873022646032861) (763413713208200) := rfl
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := rfl
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := rfl
  have hBridge9 : q11LiteralS000G032082FS48.c0 = N3.frac (-6136732948977073104150709924972975563189950460961712610381050688385954435511653175512085631565841337940276426402188852078262113596249318973424980673526231468875407636537805920970203760103312668900230353643409837264942785791724070902311656090168403875465062251802762354858911498004411927863359785550505491149085523936715774730206648286973939098819753613392262457636480784049550231984988768558581129222230780663373257495041929188654016332935079448136952349311534584428706128443990064484927639433200532455029386235369660911308992422167913188605162904507192866317592881621407456621316032655150562371577041279) (8376028381683325003284872341479585681871721125622878667278397204274319861188557826960573082817477851784357543642472180595539348703757986527417851321938250826189683552496779296361027709369466868111790310529297270059262677430484704830872344709686589511663534537926106570959180473535264434774375122913986323896158779368077138893613574773791387902397099866467443597140275235662802473145782475921563585951893886312903442890562870263956824938333192870015208975660891966569887205000967031138332335811293578866809823680319757799876155383667565749611298762567751076900324926006449806075731979689974437628422958721) := rfl
  have hBridge10 : q11LiteralS000G032082FS48.c1 = N3.frac (-24479612725447950767103307620394194994271765178586152707547802536274037901862655106512140500221419787327103522530125591722974704400257792899811930345205506588451441715735205320063160272806697323169345981455521489669229459544648860313883332012794081649705918769679286827556112718557491985908788519980203863543677280265487147449162945766005653642712345608503896643968063237804962027161924877307203014196093559532177208388312722713162561364538419268026684601229109142830862599425611414145920454904074533269582448699353596691423138426078959763154993893477667501474769743462166244428452536646349141186389771876468110862311) (31971874643990687200049549283119224202976885765889967897450880764656201468547574594473201706673692919842794782265812362370049767157644569742112254875856175325871638925596444094031645008039977798532130709897342834344525711229330586728361046248126842669813318223151281138829306624061779165889970425793112898737395764150559100688119557114567823969478092853853957511547277282119476780374000325712829327019997448636589021389572751289798796934098748761022039030586873369117935863004154629565511204963316453458404715403690183097533701477724057387309885420766123330214156784398408789994736797164656862382269815829410005393561) := rfl
  have hBridge11 : q11LiteralS000G032082FS48.s0 = N3.frac (5700733300524041904965722997701435621319490936048087824061489823634632612095270147715610380246496996903760766223790898601816942741660355891522911797351445587202383865985266475472649511898457786868841594109254066784640510165549192532435925267680279729619919628417544709846758907377501984828903273025071217116531381400401948374340982512706790713194912602530897934229996569230316923686138754529119232853856116600141580126504387643708668554110684750966341011705591229107071760582820895748776292922629255517186467859446533545205429783322639372493486384237103655172968781980358852360895518714510059854500000000) (8376028381683325003284872341479585681871721125622878667278397204274319861188557826960573082817477851784357543642472180595539348703757986527417851321938250826189683552496779296361027709369466868111790310529297270059262677430484704830872344709686589511663534537926106570959180473535264434774375122913986323896158779368077138893613574773791387902397099866467443597140275235662802473145782475921563585951893886312903442890562870263956824938333192870015208975660891966569887205000967031138332335811293578866809823680319757799876155383667565749611298762567751076900324926006449806075731979689974437628422958721) := rfl
  have hBridge12 : q11LiteralS000G032082FS48.s1 = N3.frac (20565731911681173696328245123731701248041264511687992535298099280823016183186227376274078810580391289060922691091447682904899303378093252865924351376283704965802627903555334149849787128436698805585932843568180853771522344518139988688840268504154493037952257833909814059548138426537226753840903475848518664655229788421088314162312178728202482034935932671944544218995296541850801173126331939215272995511981432045932165137695244979120861872619788044072372888225956180615824061001574396690685216283445378314688868507338739459781429330588904139957668233610488042278020496658374548667752577704275365812228654281300718750000) (31971874643990687200049549283119224202976885765889967897450880764656201468547574594473201706673692919842794782265812362370049767157644569742112254875856175325871638925596444094031645008039977798532130709897342834344525711229330586728361046248126842669813318223151281138829306624061779165889970425793112898737395764150559100688119557114567823969478092853853957511547277282119476780374000325712829327019997448636589021389572751289798796934098748761022039030586873369117935863004154629565511204963316453458404715403690183097533701477724057387309885420766123330214156784398408789994736797164656862382269815829410005393561) := rfl
  have hBridge13 : q11LiteralS000G032082FS48.v.lo = N3.frac (702398994247) (1099511627776) := rfl
  have hBridge14 : q11LiteralS000G032082FS48.v.hi = N3.frac (702398994319) (1099511627776) := rfl
  have hBridge15 : q11LiteralS000G032082FS48.d.lo = N3.frac (19667375285) (274877906944) := rfl
  have hBridge16 : q11LiteralS000G032082FS48.d.hi = N3.frac (78669502267) (1099511627776) := rfl
  have hBridge17 : q11EdgeS000G032082P00.g.lo = N3.frac (-452649001095) (1099511627776) := rfl
  have hBridge18 : q11EdgeS000G032082P00.g.hi = N3.frac (-452649001091) (1099511627776) := rfl
  have hBridge19 : q11EdgeS000G032082P00.l.lo = N3.frac (1688968252717) (2199023255552) := rfl
  have hBridge20 : q11EdgeS000G032082P00.l.hi = N3.frac (1688968252719) (2199023255552) := rfl
  have hBridge21 : q11EdgeS000G032082P00.a.lo = N3.frac (212250057219) (137438953472) := rfl
  have hBridge22 : q11EdgeS000G032082P00.a.hi = N3.frac (849000228877) (549755813888) := rfl
  have hBridge23 : (q11EdgeS000G032082PE.getD 0 dflt).g.lo = q11EdgeS000G032082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS000G032082PE.getD 0 dflt).g.lo = N3.frac (-452649001095) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS000G032082PE.getD 0 dflt).g.hi = q11EdgeS000G032082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS000G032082PE.getD 0 dflt).g.hi = N3.frac (-452649001091) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS000G032082PE.getD 0 dflt).l.lo = q11EdgeS000G032082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS000G032082PE.getD 0 dflt).l.lo = N3.frac (1688968252717) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS000G032082PE.getD 0 dflt).l.hi = q11EdgeS000G032082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS000G032082PE.getD 0 dflt).l.hi = N3.frac (1688968252719) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS000G032082PE.getD 0 dflt).a.lo = q11EdgeS000G032082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS000G032082PE.getD 0 dflt).a.lo = N3.frac (212250057219) (137438953472) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS000G032082PE.getD 0 dflt).a.hi = q11EdgeS000G032082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS000G032082PE.getD 0 dflt).a.hi = N3.frac (849000228877) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt36 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt37 : (-243156628125 : Int) * 1 < (0 : Int) * 3817068566041 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 243156628124 rfl
  have hBridge38 : q11EdgeS000G032082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (-243156628125 : Int) * (1688968252719 : Int) * (8393822544760684131909632 : Int) = (-410683825341324903121875 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge43 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) = N3.frac (-410683825341324903121875) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (-243156628125 : Int) * (1688968252717 : Int) * (8393822544760684131909632 : Int) = (-410683825340838589865625 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge48 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) = N3.frac (-410683825340838589865625) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt50 : 0 < (763413713208200 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763413713208199 rfl
  have hInt51 : (0 : Int) * 763413713208200 ≤ (873022646032861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 873022646032861 rfl
  have hBridge52 : (0 : Rat) ≤ q11EdgeS000G032082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : (873022646032861 : Int) * (212250057219 : Int) * (104922781809508551648870400 : Int) = (185299106573957530604273559 : Int) * 763413713208200 * 137438953472 := rfl
  have hBridge57 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo) = N3.frac (185299106573957530604273559) (104922781809508551648870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : (873022646032861 : Int) * (849000228877 : Int) * (419691127238034206595481600 : Int) = (741196426296703145063127097 : Int) * 763413713208200 * 549755813888 := rfl
  have hBridge62 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi) = N3.frac (741196426296703145063127097) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : ((-410683825341324903121875 : Int) * 104922781809508551648870400 + (185299106573957530604273559 : Int) * 8393822544760684131909632) * (209845563619017103297740800 : Int) = (360331117514381938630500243 : Int) * 8393822544760684131909632 * 104922781809508551648870400 := rfl
  have hBridge67 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) = N3.frac (360331117514381938630500243) (209845563619017103297740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : ((-410683825340838589865625 : Int) * 419691127238034206595481600 + (741196426296703145063127097 : Int) * 8393822544760684131909632) * (419691127238034206595481600 : Int) = (720662235029661215569845847 : Int) * 8393822544760684131909632 * 419691127238034206595481600 := rfl
  have hBridge72 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) = N3.frac (720662235029661215569845847) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS000G032082P01.g.lo = N3.frac (-277073342675) (549755813888) := rfl
  have hBridge74 : q11EdgeS000G032082P01.g.hi = N3.frac (-554146685347) (1099511627776) := rfl
  have hBridge75 : q11EdgeS000G032082P01.l.lo = N3.frac (194706468523) (274877906944) := rfl
  have hBridge76 : q11EdgeS000G032082P01.l.hi = N3.frac (778825874093) (1099511627776) := rfl
  have hBridge77 : q11EdgeS000G032082P01.a.lo = N3.frac (1696208820643) (1099511627776) := rfl
  have hBridge78 : q11EdgeS000G032082P01.a.hi = N3.frac (1696208820645) (1099511627776) := rfl
  have hBridge79 : (q11EdgeS000G032082PE.getD 1 dflt).g.lo = q11EdgeS000G032082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS000G032082PE.getD 1 dflt).g.lo = N3.frac (-277073342675) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS000G032082PE.getD 1 dflt).g.hi = q11EdgeS000G032082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS000G032082PE.getD 1 dflt).g.hi = N3.frac (-554146685347) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS000G032082PE.getD 1 dflt).l.lo = q11EdgeS000G032082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS000G032082PE.getD 1 dflt).l.lo = N3.frac (194706468523) (274877906944) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS000G032082PE.getD 1 dflt).l.hi = q11EdgeS000G032082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS000G032082PE.getD 1 dflt).l.hi = N3.frac (778825874093) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS000G032082PE.getD 1 dflt).a.lo = q11EdgeS000G032082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS000G032082PE.getD 1 dflt).a.lo = N3.frac (1696208820643) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS000G032082PE.getD 1 dflt).a.hi = q11EdgeS000G032082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS000G032082PE.getD 1 dflt).a.hi = N3.frac (1696208820645) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-243156628125 : Int) * (778825874093 : Int) * (4196911272380342065954816 : Int) = (-189376673440959672665625 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge95 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) = N3.frac (-189376673440959672665625) (4196911272380342065954816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-243156628125 : Int) * (194706468523 : Int) * (1049227818095085516488704 : Int) = (-47344168360179129009375 : Int) * 3817068566041 * 274877906944 := rfl
  have hBridge100 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) = N3.frac (-47344168360179129009375) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (873022646032861 : Int) * (1696208820643 : Int) * (839382254476068413190963200 : Int) = (1480828712822030399433149623 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge105 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo) = N3.frac (1480828712822030399433149623) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (873022646032861 : Int) * (1696208820645 : Int) * (167876450895213682638192640 : Int) = (296165742564755288945043069 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge110 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi) = N3.frac (296165742564755288945043069) (167876450895213682638192640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt112 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : ((-189376673440959672665625 : Int) * 839382254476068413190963200 + (1480828712822030399433149623 : Int) * 4196911272380342065954816) * (839382254476068413190963200 : Int) = (1442953378133838464900024623 : Int) * 4196911272380342065954816 * 839382254476068413190963200 := rfl
  have hBridge115 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) = N3.frac (1442953378133838464900024623) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt117 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt118 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt119 : ((-47344168360179129009375 : Int) * 167876450895213682638192640 + (296165742564755288945043069 : Int) * 1049227818095085516488704) * (167876450895213682638192640 : Int) = (288590675627126628303543069 : Int) * 1049227818095085516488704 * 167876450895213682638192640 := rfl
  have hBridge120 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) = N3.frac (288590675627126628303543069) (167876450895213682638192640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS000G032082P02.g.lo = N3.frac (-40448871599) (68719476736) := rfl
  have hBridge122 : q11EdgeS000G032082P02.g.hi = N3.frac (-161795486395) (274877906944) := rfl
  have hBridge123 : q11EdgeS000G032082P02.l.lo = N3.frac (1417999792111) (2199023255552) := rfl
  have hBridge124 : q11EdgeS000G032082P02.l.hi = N3.frac (1417999792113) (2199023255552) := rfl
  have hBridge125 : q11EdgeS000G032082P02.a.lo = N3.frac (423545558915) (274877906944) := rfl
  have hBridge126 : q11EdgeS000G032082P02.a.hi = N3.frac (847091117831) (549755813888) := rfl
  have hBridge127 : (q11EdgeS000G032082PE.getD 2 dflt).g.lo = q11EdgeS000G032082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS000G032082PE.getD 2 dflt).g.lo = N3.frac (-40448871599) (68719476736) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS000G032082PE.getD 2 dflt).g.hi = q11EdgeS000G032082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS000G032082PE.getD 2 dflt).g.hi = N3.frac (-161795486395) (274877906944) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS000G032082PE.getD 2 dflt).l.lo = q11EdgeS000G032082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS000G032082PE.getD 2 dflt).l.lo = N3.frac (1417999792111) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS000G032082PE.getD 2 dflt).l.hi = q11EdgeS000G032082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS000G032082PE.getD 2 dflt).l.hi = N3.frac (1417999792113) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS000G032082PE.getD 2 dflt).a.lo = q11EdgeS000G032082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS000G032082PE.getD 2 dflt).a.lo = N3.frac (423545558915) (274877906944) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS000G032082PE.getD 2 dflt).a.hi = q11EdgeS000G032082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS000G032082PE.getD 2 dflt).a.hi = N3.frac (847091117831) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt140 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt141 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt142 : (-243156628125 : Int) * (1417999792113 : Int) * (8393822544760684131909632 : Int) = (-344796048132148048978125 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge143 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) = N3.frac (-344796048132148048978125) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt145 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt146 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt147 : (-243156628125 : Int) * (1417999792111 : Int) * (8393822544760684131909632 : Int) = (-344796048131661735721875 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge148 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) = N3.frac (-344796048131661735721875) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt150 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt151 : (41969112723803420659548160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt152 : (873022646032861 : Int) * (423545558915 : Int) * (41969112723803420659548160 : Int) = (73952972911888063940301163 : Int) * 763413713208200 * 274877906944 := rfl
  have hBridge153 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo) = N3.frac (73952972911888063940301163) (41969112723803420659548160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt155 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt156 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt157 : (873022646032861 : Int) * (847091117831 : Int) * (419691127238034206595481600 : Int) = (739529729119753662049044491 : Int) * 763413713208200 * 549755813888 := rfl
  have hBridge158 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi) = N3.frac (739529729119753662049044491) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt160 : (41969112723803420659548160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt161 : (20984556361901710329774080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt162 : ((-344796048132148048978125 : Int) * 41969112723803420659548160 + (73952972911888063940301163 : Int) * 8393822544760684131909632) * (20984556361901710329774080 : Int) = (36114496335613661847705269 : Int) * 8393822544760684131909632 * 41969112723803420659548160 := rfl
  have hBridge163 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) = N3.frac (36114496335613661847705269) (20984556361901710329774080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt165 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt166 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt167 : ((-344796048131661735721875 : Int) * 419691127238034206595481600 + (739529729119753662049044491 : Int) * 8393822544760684131909632) * (419691127238034206595481600 : Int) = (722289926713170575262950741 : Int) * 8393822544760684131909632 * 419691127238034206595481600 := rfl
  have hBridge168 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) = N3.frac (722289926713170575262950741) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS000G032082P03.g.lo = N3.frac (-731199646823) (1099511627776) := rfl
  have hBridge170 : q11EdgeS000G032082P03.g.hi = N3.frac (-731199646817) (1099511627776) := rfl
  have hBridge171 : q11EdgeS000G032082P03.l.lo = N3.frac (19826298715) (34359738368) := rfl
  have hBridge172 : q11EdgeS000G032082P03.l.hi = N3.frac (1268883117765) (2199023255552) := rfl
  have hBridge173 : q11EdgeS000G032082P03.a.lo = N3.frac (1691871261751) (1099511627776) := rfl
  have hBridge174 : q11EdgeS000G032082P03.a.hi = N3.frac (1691871261753) (1099511627776) := rfl
  have hBridge175 : (q11EdgeS000G032082PE.getD 3 dflt).g.lo = q11EdgeS000G032082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS000G032082PE.getD 3 dflt).g.lo = N3.frac (-731199646823) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS000G032082PE.getD 3 dflt).g.hi = q11EdgeS000G032082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS000G032082PE.getD 3 dflt).g.hi = N3.frac (-731199646817) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS000G032082PE.getD 3 dflt).l.lo = q11EdgeS000G032082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS000G032082PE.getD 3 dflt).l.lo = N3.frac (19826298715) (34359738368) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS000G032082PE.getD 3 dflt).l.hi = q11EdgeS000G032082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS000G032082PE.getD 3 dflt).l.hi = N3.frac (1268883117765) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS000G032082PE.getD 3 dflt).a.lo = q11EdgeS000G032082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS000G032082PE.getD 3 dflt).a.lo = N3.frac (1691871261751) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS000G032082PE.getD 3 dflt).a.hi = q11EdgeS000G032082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS000G032082PE.getD 3 dflt).a.hi = N3.frac (1691871261753) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt188 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt189 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt190 : (-243156628125 : Int) * (1268883117765 : Int) * (8393822544760684131909632 : Int) = (-308537340400474686140625 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge191 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) = N3.frac (-308537340400474686140625) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt193 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt194 : (131153477261885689561088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt195 : (-243156628125 : Int) * (19826298715 : Int) * (131153477261885689561088 : Int) = (-4820895943738420359375 : Int) * 3817068566041 * 34359738368 := rfl
  have hBridge196 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) = N3.frac (-4820895943738420359375) (131153477261885689561088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt198 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt199 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt200 : (873022646032861 : Int) * (1691871261751 : Int) * (839382254476068413190963200 : Int) = (1477041925680813194678399611 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge201 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo) = N3.frac (1477041925680813194678399611) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt203 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt204 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt205 : (873022646032861 : Int) * (1691871261753 : Int) * (839382254476068413190963200 : Int) = (1477041925682559239970465333 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge206 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi) = N3.frac (1477041925682559239970465333) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt208 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt209 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt210 : ((-308537340400474686140625 : Int) * 839382254476068413190963200 + (1477041925680813194678399611 : Int) * 8393822544760684131909632) * (839382254476068413190963200 : Int) = (1446188191640765726064337111 : Int) * 8393822544760684131909632 * 839382254476068413190963200 := rfl
  have hBridge211 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) = N3.frac (1446188191640765726064337111) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (131153477261885689561088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt213 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt214 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt215 : ((-4820895943738420359375 : Int) * 839382254476068413190963200 + (1477041925682559239970465333 : Int) * 131153477261885689561088) * (839382254476068413190963200 : Int) = (1446188191642633349670465333 : Int) * 131153477261885689561088 * 839382254476068413190963200 := rfl
  have hBridge216 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) = N3.frac (1446188191642633349670465333) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS000G032082P04.g.lo = N3.frac (-402783362345) (549755813888) := rfl
  have hBridge218 : q11EdgeS000G032082P04.g.hi = N3.frac (-805566723429) (1099511627776) := rfl
  have hBridge219 : q11EdgeS000G032082P04.l.lo = N3.frac (1108926465011) (2199023255552) := rfl
  have hBridge220 : q11EdgeS000G032082P04.l.hi = N3.frac (554463233267) (1099511627776) := rfl
  have hBridge221 : q11EdgeS000G032082P04.a.lo = N3.frac (844605772601) (549755813888) := rfl
  have hBridge222 : q11EdgeS000G032082P04.a.hi = N3.frac (422302886301) (274877906944) := rfl
  have hBridge223 : (q11EdgeS000G032082PE.getD 4 dflt).g.lo = q11EdgeS000G032082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS000G032082PE.getD 4 dflt).g.lo = N3.frac (-402783362345) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS000G032082PE.getD 4 dflt).g.hi = q11EdgeS000G032082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS000G032082PE.getD 4 dflt).g.hi = N3.frac (-805566723429) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS000G032082PE.getD 4 dflt).l.lo = q11EdgeS000G032082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS000G032082PE.getD 4 dflt).l.lo = N3.frac (1108926465011) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS000G032082PE.getD 4 dflt).l.hi = q11EdgeS000G032082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS000G032082PE.getD 4 dflt).l.hi = N3.frac (554463233267) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS000G032082PE.getD 4 dflt).a.lo = q11EdgeS000G032082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS000G032082PE.getD 4 dflt).a.lo = N3.frac (844605772601) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS000G032082PE.getD 4 dflt).a.hi = q11EdgeS000G032082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS000G032082PE.getD 4 dflt).a.hi = N3.frac (422302886301) (274877906944) := hBridge233.trans hBridge222
  have hInt235 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt236 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt237 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt238 : (-243156628125 : Int) * (554463233267 : Int) * (4196911272380342065954816 : Int) = (-134821410220489047834375 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge239 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) = N3.frac (-134821410220489047834375) (4196911272380342065954816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt241 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt242 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt243 : (-243156628125 : Int) * (1108926465011 : Int) * (8393822544760684131909632 : Int) = (-269642820070650551034375 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge244 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) = N3.frac (-269642820070650551034375) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt246 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt247 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt248 : (873022646032861 : Int) * (844605772601 : Int) * (419691127238034206595481600 : Int) = (737359966450753912539441461 : Int) * 763413713208200 * 549755813888 := rfl
  have hBridge249 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo) = N3.frac (737359966450753912539441461) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt251 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt252 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt253 : (873022646032861 : Int) * (422302886301 : Int) * (209845563619017103297740800 : Int) = (368679983225813467592737161 : Int) * 763413713208200 * 274877906944 := rfl
  have hBridge254 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi) = N3.frac (368679983225813467592737161) (209845563619017103297740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt256 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt257 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt258 : ((-134821410220489047834375 : Int) * 419691127238034206595481600 + (737359966450753912539441461 : Int) * 4196911272380342065954816) * (419691127238034206595481600 : Int) = (723877825428705007756003961 : Int) * 4196911272380342065954816 * 419691127238034206595481600 := rfl
  have hBridge259 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) = N3.frac (723877825428705007756003961) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt261 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt262 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt263 : ((-269642820070650551034375 : Int) * 209845563619017103297740800 + (368679983225813467592737161 : Int) * 8393822544760684131909632) * (104922781809508551648870400 : Int) = (180969456362023601908438893 : Int) * 8393822544760684131909632 * 209845563619017103297740800 := rfl
  have hBridge264 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) = N3.frac (180969456362023601908438893) (104922781809508551648870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS000G032082P05.g.lo = N3.frac (-869554538705) (1099511627776) := rfl
  have hBridge266 : q11EdgeS000G032082P05.g.hi = N3.frac (-434777269351) (549755813888) := rfl
  have hBridge267 : q11EdgeS000G032082P05.l.lo = N3.frac (468215802171) (1099511627776) := rfl
  have hBridge268 : q11EdgeS000G032082P05.l.hi = N3.frac (117053950543) (274877906944) := rfl
  have hBridge269 : q11EdgeS000G032082P05.a.lo = N3.frac (1686117741373) (1099511627776) := rfl
  have hBridge270 : q11EdgeS000G032082P05.a.hi = N3.frac (1686117741375) (1099511627776) := rfl
  have hBridge271 : (q11EdgeS000G032082PE.getD 5 dflt).g.lo = q11EdgeS000G032082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS000G032082PE.getD 5 dflt).g.lo = N3.frac (-869554538705) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS000G032082PE.getD 5 dflt).g.hi = q11EdgeS000G032082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS000G032082PE.getD 5 dflt).g.hi = N3.frac (-434777269351) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS000G032082PE.getD 5 dflt).l.lo = q11EdgeS000G032082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS000G032082PE.getD 5 dflt).l.lo = N3.frac (468215802171) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS000G032082PE.getD 5 dflt).l.hi = q11EdgeS000G032082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS000G032082PE.getD 5 dflt).l.hi = N3.frac (117053950543) (274877906944) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS000G032082PE.getD 5 dflt).a.lo = q11EdgeS000G032082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS000G032082PE.getD 5 dflt).a.lo = N3.frac (1686117741373) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS000G032082PE.getD 5 dflt).a.hi = q11EdgeS000G032082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS000G032082PE.getD 5 dflt).a.hi = N3.frac (1686117741375) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt284 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt285 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt286 : (-243156628125 : Int) * (117053950543 : Int) * (1049227818095085516488704 : Int) = (-28462443922746392821875 : Int) * 3817068566041 * 274877906944 := rfl
  have hBridge287 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) = N3.frac (-28462443922746392821875) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt289 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt290 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt291 : (-243156628125 : Int) * (468215802171 : Int) * (4196911272380342065954816 : Int) = (-113849775690742414659375 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge292 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) = N3.frac (-113849775690742414659375) (4196911272380342065954816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt294 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt295 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt296 : (873022646032861 : Int) * (1686117741373 : Int) * (839382254476068413190963200 : Int) = (1472018972096407648057258153 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge297 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo) = N3.frac (1472018972096407648057258153) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt299 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt300 : (33575290179042736527638528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt301 : (873022646032861 : Int) * (1686117741375 : Int) * (33575290179042736527638528 : Int) = (58880758883926147733972955 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge302 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi) = N3.frac (58880758883926147733972955) (33575290179042736527638528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt304 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt305 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt306 : ((-28462443922746392821875 : Int) * 839382254476068413190963200 + (1472018972096407648057258153 : Int) * 1049227818095085516488704) * (839382254476068413190963200 : Int) = (1449249016958210533799758153 : Int) * 1049227818095085516488704 * 839382254476068413190963200 := rfl
  have hBridge307 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) = N3.frac (1449249016958210533799758153) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt309 : (33575290179042736527638528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt310 : (33575290179042736527638528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt311 : ((-113849775690742414659375 : Int) * 33575290179042736527638528 + (58880758883926147733972955 : Int) * 4196911272380342065954816) * (33575290179042736527638528 : Int) = (57969960678400208416697955 : Int) * 4196911272380342065954816 * 33575290179042736527638528 := rfl
  have hBridge312 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) = N3.frac (57969960678400208416697955) (33575290179042736527638528) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS000G032082P06.g.lo = N3.frac (-461157737595) (549755813888) := rfl
  have hBridge314 : q11EdgeS000G032082P06.g.hi = N3.frac (-230578868797) (274877906944) := rfl
  have hBridge315 : q11EdgeS000G032082P06.l.lo = N3.frac (93658464301) (274877906944) := rfl
  have hBridge316 : q11EdgeS000G032082P06.l.hi = N3.frac (374633857205) (1099511627776) := rfl
  have hBridge317 : q11EdgeS000G032082P06.a.lo = N3.frac (841237100715) (549755813888) := rfl
  have hBridge318 : q11EdgeS000G032082P06.a.hi = N3.frac (210309275179) (137438953472) := rfl
  have hBridge319 : (q11EdgeS000G032082PE.getD 6 dflt).g.lo = q11EdgeS000G032082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS000G032082PE.getD 6 dflt).g.lo = N3.frac (-461157737595) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS000G032082PE.getD 6 dflt).g.hi = q11EdgeS000G032082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS000G032082PE.getD 6 dflt).g.hi = N3.frac (-230578868797) (274877906944) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS000G032082PE.getD 6 dflt).l.lo = q11EdgeS000G032082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS000G032082PE.getD 6 dflt).l.lo = N3.frac (93658464301) (274877906944) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS000G032082PE.getD 6 dflt).l.hi = q11EdgeS000G032082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS000G032082PE.getD 6 dflt).l.hi = N3.frac (374633857205) (1099511627776) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS000G032082PE.getD 6 dflt).a.lo = q11EdgeS000G032082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS000G032082PE.getD 6 dflt).a.lo = N3.frac (841237100715) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS000G032082PE.getD 6 dflt).a.hi = q11EdgeS000G032082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS000G032082PE.getD 6 dflt).a.hi = N3.frac (210309275179) (137438953472) := hBridge329.trans hBridge318
  have hInt331 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt332 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt333 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt334 : (-243156628125 : Int) * (374633857205 : Int) * (4196911272380342065954816 : Int) = (-91094705499430536890625 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge335 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) = N3.frac (-91094705499430536890625) (4196911272380342065954816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt337 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt338 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt339 : (-243156628125 : Int) * (93658464301 : Int) * (1049227818095085516488704 : Int) = (-22773676374796845065625 : Int) * 3817068566041 * 274877906944 := rfl
  have hBridge340 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) = N3.frac (-22773676374796845065625) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt342 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt343 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt344 : (873022646032861 : Int) * (841237100715 : Int) * (83938225447606841319096320 : Int) = (146883807921444336851319123 : Int) * 763413713208200 * 549755813888 := rfl
  have hBridge345 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo) = N3.frac (146883807921444336851319123) (83938225447606841319096320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt347 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt348 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt349 : (873022646032861 : Int) * (210309275179 : Int) * (104922781809508551648870400 : Int) = (183604759902023676725657119 : Int) * 763413713208200 * 137438953472 := rfl
  have hBridge350 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi) = N3.frac (183604759902023676725657119) (104922781809508551648870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt352 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt353 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt354 : ((-91094705499430536890625 : Int) * 83938225447606841319096320 + (146883807921444336851319123 : Int) * 4196911272380342065954816) * (83938225447606841319096320 : Int) = (145061913811455726113506623 : Int) * 4196911272380342065954816 * 83938225447606841319096320 := rfl
  have hBridge355 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) = N3.frac (145061913811455726113506623) (83938225447606841319096320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt357 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt358 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt359 : ((-22773676374796845065625 : Int) * 104922781809508551648870400 + (183604759902023676725657119 : Int) * 1049227818095085516488704) * (104922781809508551648870400 : Int) = (181327392264543992219094619 : Int) * 1049227818095085516488704 * 104922781809508551648870400 := rfl
  have hBridge360 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) = N3.frac (181327392264543992219094619) (104922781809508551648870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS000G032082P07.g.lo = N3.frac (-240712805505) (274877906944) := rfl
  have hBridge362 : q11EdgeS000G032082P07.g.hi = N3.frac (-962851222017) (1099511627776) := rfl
  have hBridge363 : q11EdgeS000G032082P07.l.lo = N3.frac (17022219307) (68719476736) := rfl
  have hBridge364 : q11EdgeS000G032082P07.l.hi = N3.frac (544711017827) (2199023255552) := rfl
  have hBridge365 : q11EdgeS000G032082P07.a.lo = N3.frac (1678120221281) (1099511627776) := rfl
  have hBridge366 : q11EdgeS000G032082P07.a.hi = N3.frac (1678120221283) (1099511627776) := rfl
  have hBridge367 : (q11EdgeS000G032082PE.getD 7 dflt).g.lo = q11EdgeS000G032082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS000G032082PE.getD 7 dflt).g.lo = N3.frac (-240712805505) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS000G032082PE.getD 7 dflt).g.hi = q11EdgeS000G032082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS000G032082PE.getD 7 dflt).g.hi = N3.frac (-962851222017) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS000G032082PE.getD 7 dflt).l.lo = q11EdgeS000G032082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS000G032082PE.getD 7 dflt).l.lo = N3.frac (17022219307) (68719476736) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS000G032082PE.getD 7 dflt).l.hi = q11EdgeS000G032082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS000G032082PE.getD 7 dflt).l.hi = N3.frac (544711017827) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS000G032082PE.getD 7 dflt).a.lo = q11EdgeS000G032082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS000G032082PE.getD 7 dflt).a.lo = N3.frac (1678120221281) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS000G032082PE.getD 7 dflt).a.hi = q11EdgeS000G032082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS000G032082PE.getD 7 dflt).a.hi = N3.frac (1678120221283) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt380 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt381 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt382 : (-243156628125 : Int) * (544711017827 : Int) * (8393822544760684131909632 : Int) = (-132450094397350084584375 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge383 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) = N3.frac (-132450094397350084584375) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt385 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt386 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt387 : (-243156628125 : Int) * (17022219307 : Int) * (262306954523771379122176 : Int) = (-4139065449894394209375 : Int) * 3817068566041 * 68719476736 := rfl
  have hBridge388 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) = N3.frac (-4139065449894394209375) (262306954523771379122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt390 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt391 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt392 : (873022646032861 : Int) * (1678120221281 : Int) * (839382254476068413190963200 : Int) = (1465036955943988838117514941 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge393 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo) = N3.frac (1465036955943988838117514941) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt395 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt396 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt397 : (873022646032861 : Int) * (1678120221283 : Int) * (839382254476068413190963200 : Int) = (1465036955945734883409580663 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge398 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi) = N3.frac (1465036955945734883409580663) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt400 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt401 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt402 : ((-132450094397350084584375 : Int) * 839382254476068413190963200 + (1465036955943988838117514941 : Int) * 8393822544760684131909632) * (839382254476068413190963200 : Int) = (1451791946504253829659077441 : Int) * 8393822544760684131909632 * 839382254476068413190963200 := rfl
  have hBridge403 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) = N3.frac (1451791946504253829659077441) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt405 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt406 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt407 : ((-4139065449894394209375 : Int) * 839382254476068413190963200 + (1465036955945734883409580663 : Int) * 262306954523771379122176) * (839382254476068413190963200 : Int) = (1451791946506072821939580663 : Int) * 262306954523771379122176 * 839382254476068413190963200 := rfl
  have hBridge408 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) = N3.frac (1451791946506072821939580663) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS000G032082P08.g.lo = N3.frac (-989968684171) (1099511627776) := rfl
  have hBridge410 : q11EdgeS000G032082P08.g.hi = N3.frac (-494984341087) (549755813888) := rfl
  have hBridge411 : q11EdgeS000G032082P08.l.lo = N3.frac (79800653651) (549755813888) := rfl
  have hBridge412 : q11EdgeS000G032082P08.l.hi = N3.frac (319202618061) (2199023255552) := rfl
  have hBridge413 : q11EdgeS000G032082P08.a.lo = N3.frac (1672825752663) (1099511627776) := rfl
  have hBridge414 : q11EdgeS000G032082P08.a.hi = N3.frac (1672825752665) (1099511627776) := rfl
  have hBridge415 : (q11EdgeS000G032082PE.getD 8 dflt).g.lo = q11EdgeS000G032082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS000G032082PE.getD 8 dflt).g.lo = N3.frac (-989968684171) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS000G032082PE.getD 8 dflt).g.hi = q11EdgeS000G032082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS000G032082PE.getD 8 dflt).g.hi = N3.frac (-494984341087) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS000G032082PE.getD 8 dflt).l.lo = q11EdgeS000G032082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS000G032082PE.getD 8 dflt).l.lo = N3.frac (79800653651) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS000G032082PE.getD 8 dflt).l.hi = q11EdgeS000G032082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS000G032082PE.getD 8 dflt).l.hi = N3.frac (319202618061) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS000G032082PE.getD 8 dflt).a.lo = q11EdgeS000G032082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS000G032082PE.getD 8 dflt).a.lo = N3.frac (1672825752663) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS000G032082PE.getD 8 dflt).a.hi = q11EdgeS000G032082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS000G032082PE.getD 8 dflt).a.hi = N3.frac (1672825752665) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt428 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt429 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt430 : (-243156628125 : Int) * (319202618061 : Int) * (8393822544760684131909632 : Int) = (-77616232296384985565625 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge431 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) = N3.frac (-77616232296384985565625) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt433 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt434 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt435 : (-243156628125 : Int) * (79800653651 : Int) * (2098455636190171032977408 : Int) = (-19404057863948130534375 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge436 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) = N3.frac (-19404057863948130534375) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt438 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt439 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt440 : (873022646032861 : Int) * (1672825752663 : Int) * (839382254476068413190963200 : Int) = (1460414764941764533356258843 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge441 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo) = N3.frac (1460414764941764533356258843) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt443 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt444 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt445 : (873022646032861 : Int) * (1672825752665 : Int) * (167876450895213682638192640 : Int) = (292082952988702115729664913 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge446 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi) = N3.frac (292082952988702115729664913) (167876450895213682638192640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt448 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt449 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt450 : ((-77616232296384985565625 : Int) * 839382254476068413190963200 + (1460414764941764533356258843 : Int) * 8393822544760684131909632) * (839382254476068413190963200 : Int) = (1452653141712126034799696343 : Int) * 8393822544760684131909632 * 839382254476068413190963200 := rfl
  have hBridge451 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo)) = N3.frac (1452653141712126034799696343) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt453 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt454 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt455 : ((-19404057863948130534375 : Int) * 167876450895213682638192640 + (292082952988702115729664913 : Int) * 2098455636190171032977408) * (167876450895213682638192640 : Int) = (290530628359586265286914913 : Int) * 2098455636190171032977408 * 167876450895213682638192640 := rfl
  have hBridge456 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi)) = N3.frac (290530628359586265286914913) (167876450895213682638192640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS000G032082F00.g.lo = N3.frac (309904943245) (1099511627776) := rfl
  have hBridge458 : q11EdgeS000G032082F00.g.hi = N3.frac (19369058953) (68719476736) := rfl
  have hBridge459 : q11EdgeS000G032082F00.l.lo = N3.frac (1172696743145) (1099511627776) := rfl
  have hBridge460 : q11EdgeS000G032082F00.l.hi = N3.frac (2345393486291) (2199023255552) := rfl
  have hBridge461 : q11EdgeS000G032082F00.a.lo = N3.frac (213189218165) (137438953472) := rfl
  have hBridge462 : q11EdgeS000G032082F00.a.hi = N3.frac (852756872661) (549755813888) := rfl
  have hBridge463 : (q11EdgeS000G032082FE.getD 0 dflt).g.lo = q11EdgeS000G032082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS000G032082FE.getD 0 dflt).g.lo = N3.frac (309904943245) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS000G032082FE.getD 0 dflt).g.hi = q11EdgeS000G032082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS000G032082FE.getD 0 dflt).g.hi = N3.frac (19369058953) (68719476736) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS000G032082FE.getD 0 dflt).l.lo = q11EdgeS000G032082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS000G032082FE.getD 0 dflt).l.lo = N3.frac (1172696743145) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS000G032082FE.getD 0 dflt).l.hi = q11EdgeS000G032082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS000G032082FE.getD 0 dflt).l.hi = N3.frac (2345393486291) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS000G032082FE.getD 0 dflt).a.lo = q11EdgeS000G032082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS000G032082FE.getD 0 dflt).a.lo = N3.frac (213189218165) (137438953472) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS000G032082FE.getD 0 dflt).a.hi = q11EdgeS000G032082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS000G032082FE.getD 0 dflt).a.hi = N3.frac (852756872661) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt476 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt477 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt478 : (-243156628125 : Int) * (2345393486291 : Int) * (8393822544760684131909632 : Int) = (-570297971752857972534375 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge479 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) = N3.frac (-570297971752857972534375) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt481 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt482 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt483 : (-243156628125 : Int) * (1172696743145 : Int) * (4196911272380342065954816 : Int) = (-285148985876307407953125 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge484 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) = N3.frac (-285148985876307407953125) (4196911272380342065954816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt486 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt487 : (20984556361901710329774080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt488 : (873022646032861 : Int) * (213189218165 : Int) * (20984556361901710329774080 : Int) = (37223803069617035097624013 : Int) * 763413713208200 * 137438953472 := rfl
  have hBridge489 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo) = N3.frac (37223803069617035097624013) (20984556361901710329774080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt491 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt492 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt493 : (873022646032861 : Int) * (852756872661 : Int) * (419691127238034206595481600 : Int) = (744476061393213724598513121 : Int) * 763413713208200 * 549755813888 := rfl
  have hBridge494 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi) = N3.frac (744476061393213724598513121) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt496 : (20984556361901710329774080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt497 : (41969112723803420659548160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt498 : ((-570297971752857972534375 : Int) * 20984556361901710329774080 + (37223803069617035097624013 : Int) * 8393822544760684131909632) * (41969112723803420659548160 : Int) = (71596116280469780332576151 : Int) * 8393822544760684131909632 * 20984556361901710329774080 := rfl
  have hBridge499 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) = N3.frac (71596116280469780332576151) (41969112723803420659548160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt501 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt502 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt503 : ((-285148985876307407953125 : Int) * 419691127238034206595481600 + (744476061393213724598513121 : Int) * 4196911272380342065954816) * (419691127238034206595481600 : Int) = (715961162805582983803200621 : Int) * 4196911272380342065954816 * 419691127238034206595481600 := rfl
  have hBridge504 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) = N3.frac (715961162805582983803200621) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS000G032082F01.g.lo = N3.frac (1653195288231) (1099511627776) := rfl
  have hBridge506 : q11EdgeS000G032082F01.g.hi = N3.frac (413298822059) (274877906944) := rfl
  have hBridge507 : q11EdgeS000G032082F01.l.lo = N3.frac (1497882642749) (1099511627776) := rfl
  have hBridge508 : q11EdgeS000G032082F01.l.hi = N3.frac (748941321375) (549755813888) := rfl
  have hBridge509 : q11EdgeS000G032082F01.a.lo = N3.frac (1711043199701) (1099511627776) := rfl
  have hBridge510 : q11EdgeS000G032082F01.a.hi = N3.frac (1711043199703) (1099511627776) := rfl
  have hBridge511 : (q11EdgeS000G032082FE.getD 1 dflt).g.lo = q11EdgeS000G032082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS000G032082FE.getD 1 dflt).g.lo = N3.frac (1653195288231) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS000G032082FE.getD 1 dflt).g.hi = q11EdgeS000G032082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS000G032082FE.getD 1 dflt).g.hi = N3.frac (413298822059) (274877906944) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS000G032082FE.getD 1 dflt).l.lo = q11EdgeS000G032082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS000G032082FE.getD 1 dflt).l.lo = N3.frac (1497882642749) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS000G032082FE.getD 1 dflt).l.hi = q11EdgeS000G032082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS000G032082FE.getD 1 dflt).l.hi = N3.frac (748941321375) (549755813888) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS000G032082FE.getD 1 dflt).a.lo = q11EdgeS000G032082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS000G032082FE.getD 1 dflt).a.lo = N3.frac (1711043199701) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS000G032082FE.getD 1 dflt).a.hi = q11EdgeS000G032082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS000G032082FE.getD 1 dflt).a.hi = N3.frac (1711043199703) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt524 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt525 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt526 : (-243156628125 : Int) * (748941321375 : Int) * (2098455636190171032977408 : Int) = (-182110046369026988671875 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge527 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) = N3.frac (-182110046369026988671875) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt529 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt530 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt531 : (-243156628125 : Int) * (1497882642749 : Int) * (4196911272380342065954816 : Int) = (-364220092737810820715625 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge532 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) = N3.frac (-364220092737810820715625) (4196911272380342065954816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt534 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt535 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt536 : (873022646032861 : Int) * (1711043199701 : Int) * (839382254476068413190963200 : Int) = (1493779461679500019431374561 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge537 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo) = N3.frac (1493779461679500019431374561) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt539 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt540 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt541 : (873022646032861 : Int) * (1711043199703 : Int) * (839382254476068413190963200 : Int) = (1493779461681246064723440283 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge542 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi) = N3.frac (1493779461681246064723440283) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt544 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt545 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt546 : ((-182110046369026988671875 : Int) * 839382254476068413190963200 + (1493779461679500019431374561 : Int) * 2098455636190171032977408) * (839382254476068413190963200 : Int) = (1420935443131889223962624561 : Int) * 2098455636190171032977408 * 839382254476068413190963200 := rfl
  have hBridge547 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) = N3.frac (1420935443131889223962624561) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt549 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt550 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt551 : ((-364220092737810820715625 : Int) * 839382254476068413190963200 + (1493779461681246064723440283 : Int) * 4196911272380342065954816) * (839382254476068413190963200 : Int) = (1420935443133683900580315283 : Int) * 4196911272380342065954816 * 839382254476068413190963200 := rfl
  have hBridge552 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) = N3.frac (1420935443133683900580315283) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS000G032082F02.g.lo = N3.frac (3281161512415) (1099511627776) := rfl
  have hBridge554 : q11EdgeS000G032082F02.g.hi = N3.frac (820290378131) (274877906944) := rfl
  have hBridge555 : q11EdgeS000G032082F02.l.lo = N3.frac (3497072325847) (2199023255552) := rfl
  have hBridge556 : q11EdgeS000G032082F02.l.hi = N3.frac (3497072325891) (2199023255552) := rfl
  have hBridge557 : q11EdgeS000G032082F02.a.lo = N3.frac (857159174585) (549755813888) := rfl
  have hBridge558 : q11EdgeS000G032082F02.a.hi = N3.frac (428579587293) (274877906944) := rfl
  have hBridge559 : (q11EdgeS000G032082FE.getD 2 dflt).g.lo = q11EdgeS000G032082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS000G032082FE.getD 2 dflt).g.lo = N3.frac (3281161512415) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS000G032082FE.getD 2 dflt).g.hi = q11EdgeS000G032082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS000G032082FE.getD 2 dflt).g.hi = N3.frac (820290378131) (274877906944) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS000G032082FE.getD 2 dflt).l.lo = q11EdgeS000G032082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS000G032082FE.getD 2 dflt).l.lo = N3.frac (3497072325847) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS000G032082FE.getD 2 dflt).l.hi = q11EdgeS000G032082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS000G032082FE.getD 2 dflt).l.hi = N3.frac (3497072325891) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS000G032082FE.getD 2 dflt).a.lo = q11EdgeS000G032082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS000G032082FE.getD 2 dflt).a.lo = N3.frac (857159174585) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS000G032082FE.getD 2 dflt).a.hi = q11EdgeS000G032082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS000G032082FE.getD 2 dflt).a.hi = N3.frac (428579587293) (274877906944) := hBridge569.trans hBridge558
  have hInt571 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt572 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt573 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt574 : (-243156628125 : Int) * (3497072325891 : Int) * (8393822544760684131909632 : Int) = (-850336315072906696284375 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge575 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) = N3.frac (-850336315072906696284375) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt577 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt578 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt579 : (-243156628125 : Int) * (3497072325847 : Int) * (8393822544760684131909632 : Int) = (-850336315062207804646875 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge580 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) = N3.frac (-850336315062207804646875) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt582 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt583 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt584 : (873022646032861 : Int) * (857159174585 : Int) * (83938225447606841319096320 : Int) = (149663874133507951909207537 : Int) * 763413713208200 * 549755813888 := rfl
  have hBridge585 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo) = N3.frac (149663874133507951909207537) (83938225447606841319096320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt587 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt588 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt589 : (873022646032861 : Int) * (428579587293 : Int) * (209845563619017103297740800 : Int) = (374159685334206391096035273 : Int) * 763413713208200 * 274877906944 := rfl
  have hBridge590 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi) = N3.frac (374159685334206391096035273) (209845563619017103297740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt592 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt593 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt594 : ((-850336315072906696284375 : Int) * 83938225447606841319096320 + (149663874133507951909207537 : Int) * 8393822544760684131909632) * (83938225447606841319096320 : Int) = (141160510982778884946363787 : Int) * 8393822544760684131909632 * 83938225447606841319096320 := rfl
  have hBridge595 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) = N3.frac (141160510982778884946363787) (83938225447606841319096320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt597 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt598 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt599 : ((-850336315062207804646875 : Int) * 209845563619017103297740800 + (374159685334206391096035273 : Int) * 8393822544760684131909632) * (104922781809508551648870400 : Int) = (176450638728825597989931699 : Int) * 8393822544760684131909632 * 209845563619017103297740800 := rfl
  have hBridge600 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) = N3.frac (176450638728825597989931699) (104922781809508551648870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS000G032082F03.g.lo = N3.frac (5134845531617) (1099511627776) := rfl
  have hBridge602 : q11EdgeS000G032082F03.g.hi = N3.frac (641855691453) (137438953472) := rfl
  have hBridge603 : q11EdgeS000G032082F03.l.lo = N3.frac (3905056846429) (2199023255552) := rfl
  have hBridge604 : q11EdgeS000G032082F03.l.hi = N3.frac (3905056846431) (2199023255552) := rfl
  have hBridge605 : q11EdgeS000G032082F03.a.lo = N3.frac (1716484311479) (1099511627776) := rfl
  have hBridge606 : q11EdgeS000G032082F03.a.hi = N3.frac (1716484311481) (1099511627776) := rfl
  have hBridge607 : (q11EdgeS000G032082FE.getD 3 dflt).g.lo = q11EdgeS000G032082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS000G032082FE.getD 3 dflt).g.lo = N3.frac (5134845531617) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS000G032082FE.getD 3 dflt).g.hi = q11EdgeS000G032082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS000G032082FE.getD 3 dflt).g.hi = N3.frac (641855691453) (137438953472) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS000G032082FE.getD 3 dflt).l.lo = q11EdgeS000G032082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS000G032082FE.getD 3 dflt).l.lo = N3.frac (3905056846429) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS000G032082FE.getD 3 dflt).l.hi = q11EdgeS000G032082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS000G032082FE.getD 3 dflt).l.hi = N3.frac (3905056846431) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS000G032082FE.getD 3 dflt).a.lo = q11EdgeS000G032082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS000G032082FE.getD 3 dflt).a.lo = N3.frac (1716484311479) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS000G032082FE.getD 3 dflt).a.hi = q11EdgeS000G032082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS000G032082FE.getD 3 dflt).a.hi = N3.frac (1716484311481) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt620 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt621 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt622 : (-243156628125 : Int) * (3905056846431 : Int) * (8393822544760684131909632 : Int) = (-949540455414607900471875 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge623 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) = N3.frac (-949540455414607900471875) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt625 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt626 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt627 : (-243156628125 : Int) * (3905056846429 : Int) * (8393822544760684131909632 : Int) = (-949540455414121587215625 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge628 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) = N3.frac (-949540455414121587215625) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt630 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt631 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt632 : (873022646032861 : Int) * (1716484311479 : Int) * (839382254476068413190963200 : Int) = (1498529675481290144393511419 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge633 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo) = N3.frac (1498529675481290144393511419) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt635 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt636 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt637 : (873022646032861 : Int) * (1716484311481 : Int) * (839382254476068413190963200 : Int) = (1498529675483036189685577141 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge638 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi) = N3.frac (1498529675483036189685577141) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt640 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt641 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt642 : ((-949540455414607900471875 : Int) * 839382254476068413190963200 + (1498529675481290144393511419 : Int) * 8393822544760684131909632) * (839382254476068413190963200 : Int) = (1403575629939829354346323919 : Int) * 8393822544760684131909632 * 839382254476068413190963200 := rfl
  have hBridge643 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)) = N3.frac (1403575629939829354346323919) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt645 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt646 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt647 : ((-949540455414121587215625 : Int) * 839382254476068413190963200 + (1498529675483036189685577141 : Int) * 8393822544760684131909632) * (839382254476068413190963200 : Int) = (1403575629941624030964014641 : Int) * 8393822544760684131909632 * 839382254476068413190963200 := rfl
  have hBridge648 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)) = N3.frac (1403575629941624030964014641) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS000G032082F04.g.lo = N3.frac (3587809073889) (549755813888) := rfl
  have hBridge650 : q11EdgeS000G032082F04.g.hi = N3.frac (7175618148003) (1099511627776) := rfl
  have hBridge651 : q11EdgeS000G032082F04.l.lo = N3.frac (4249068550179) (2199023255552) := rfl
  have hBridge652 : q11EdgeS000G032082F04.l.hi = N3.frac (1062267137561) (549755813888) := rfl
  have hBridge653 : q11EdgeS000G032082F04.a.lo = N3.frac (1718022947211) (1099511627776) := rfl
  have hBridge654 : q11EdgeS000G032082F04.a.hi = N3.frac (1718022947213) (1099511627776) := rfl
  have hBridge655 : (q11EdgeS000G032082FE.getD 4 dflt).g.lo = q11EdgeS000G032082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS000G032082FE.getD 4 dflt).g.lo = N3.frac (3587809073889) (549755813888) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS000G032082FE.getD 4 dflt).g.hi = q11EdgeS000G032082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS000G032082FE.getD 4 dflt).g.hi = N3.frac (7175618148003) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS000G032082FE.getD 4 dflt).l.lo = q11EdgeS000G032082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS000G032082FE.getD 4 dflt).l.lo = N3.frac (4249068550179) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS000G032082FE.getD 4 dflt).l.hi = q11EdgeS000G032082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS000G032082FE.getD 4 dflt).l.hi = N3.frac (1062267137561) (549755813888) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS000G032082FE.getD 4 dflt).a.lo = q11EdgeS000G032082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS000G032082FE.getD 4 dflt).a.lo = N3.frac (1718022947211) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS000G032082FE.getD 4 dflt).a.hi = q11EdgeS000G032082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS000G032082FE.getD 4 dflt).a.hi = N3.frac (1718022947213) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt668 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt669 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt670 : (-243156628125 : Int) * (1062267137561 : Int) * (2098455636190171032977408 : Int) = (-258297295337328296503125 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge671 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.hi) = N3.frac (-258297295337328296503125) (2098455636190171032977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt673 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt674 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt675 : (-243156628125 : Int) * (4249068550179 : Int) * (8393822544760684131909632 : Int) = (-1033189181333508005184375 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge676 : (q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.lo) = N3.frac (-1033189181333508005184375) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt678 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt679 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt680 : (873022646032861 : Int) * (1718022947211 : Int) * (839382254476068413190963200 : Int) = (1499872939319321492374300671 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge681 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.lo) = N3.frac (1499872939319321492374300671) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt683 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt684 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt685 : (873022646032861 : Int) * (1718022947213 : Int) * (839382254476068413190963200 : Int) = (1499872939321067537666366393 : Int) * 763413713208200 * 1099511627776 := rfl
  have hBridge686 : (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.hi) = N3.frac (1499872939321067537666366393) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (2098455636190171032977408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt688 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt689 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt690 : ((-258297295337328296503125 : Int) * 839382254476068413190963200 + (1499872939319321492374300671 : Int) * 2098455636190171032977408) * (839382254476068413190963200 : Int) = (1396554021184390173773050671 : Int) * 2098455636190171032977408 * 839382254476068413190963200 := rfl
  have hBridge691 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.lo)) = N3.frac (1396554021184390173773050671) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt693 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt694 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt695 : ((-1033189181333508005184375 : Int) * 839382254476068413190963200 + (1499872939321067537666366393 : Int) * 8393822544760684131909632) * (839382254476068413190963200 : Int) = (1396554021187716737147928893 : Int) * 8393822544760684131909632 * 839382254476068413190963200 := rfl
  have hBridge696 : ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.hi)) = N3.frac (1396554021187716737147928893) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS000G032082E0.g.lo = N3.frac (-226175600175) (1099511627776) := rfl
  have hBridge698 : q11EdgeS000G032082E0.g.hi = N3.frac (-226175599915) (1099511627776) := rfl
  have hBridge699 : q11EdgeS000G032082E0.l.lo = N3.frac (965099671219) (1099511627776) := rfl
  have hBridge700 : q11EdgeS000G032082E0.l.hi = N3.frac (1930199342653) (2199023255552) := rfl
  have hBridge701 : q11EdgeS000G032082E0.a.lo = N3.frac (850512655771) (549755813888) := rfl
  have hBridge702 : q11EdgeS000G032082E0.a.hi = N3.frac (212628163943) (137438953472) := rfl
  have hInt703 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt704 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt705 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt706 : (-243156628125 : Int) * (1930199342653 : Int) * (8393822544760684131909632 : Int) = (-469340763768594971915625 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge707 : (q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) = N3.frac (-469340763768594971915625) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt709 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt710 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt711 : (-243156628125 : Int) * (965099671219 : Int) * (4196911272380342065954816 : Int) = (-234670381858158148434375 : Int) * 3817068566041 * 1099511627776 := rfl
  have hBridge712 : (q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) = N3.frac (-234670381858158148434375) (4196911272380342065954816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt714 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt715 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt716 : (873022646032861 : Int) * (850512655771 : Int) * (419691127238034206595481600 : Int) = (742516809225634286447290831 : Int) * 763413713208200 * 549755813888 := rfl
  have hBridge717 : (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo) = N3.frac (742516809225634286447290831) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt719 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt720 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt721 : (873022646032861 : Int) * (212628163943 : Int) * (104922781809508551648870400 : Int) = (185629202306626827273330923 : Int) * 763413713208200 * 137438953472 := rfl
  have hBridge722 : (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi) = N3.frac (185629202306626827273330923) (104922781809508551648870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt724 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt725 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt726 : ((-469340763768594971915625 : Int) * 419691127238034206595481600 + (742516809225634286447290831 : Int) * 8393822544760684131909632) * (419691127238034206595481600 : Int) = (719049771037204537851509581 : Int) * 8393822544760684131909632 * 419691127238034206595481600 := rfl
  have hBridge727 : ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)) = N3.frac (719049771037204537851509581) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt729 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt730 : (26230695452377137912217600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt731 : ((-234670381858158148434375 : Int) * 104922781809508551648870400 + (185629202306626827273330923 : Int) * 4196911272380342065954816) * (26230695452377137912217600 : Int) = (44940610690043218390617887 : Int) * 4196911272380342065954816 * 104922781809508551648870400 := rfl
  have hBridge732 : ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)) = N3.frac (44940610690043218390617887) (26230695452377137912217600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS000G032082E2.g.lo = N3.frac (-753468441123) (1099511627776) := rfl
  have hBridge734 : q11EdgeS000G032082E2.g.hi = N3.frac (-753468440425) (1099511627776) := rfl
  have hBridge735 : q11EdgeS000G032082E2.l.lo = N3.frac (-1967018817945) (2199023255552) := rfl
  have hBridge736 : q11EdgeS000G032082E2.l.hi = N3.frac (-1967018814503) (2199023255552) := rfl
  have hBridge737 : q11EdgeS000G032082E2.a.lo = N3.frac (786571584049) (549755813888) := rfl
  have hBridge738 : q11EdgeS000G032082E2.a.hi = N3.frac (393285792025) (274877906944) := rfl
  have hInt739 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt740 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt741 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt742 : (-243156628125 : Int) * (-1967018814503 : Int) * (8393822544760684131909632 : Int) = (478293662392984327696875 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge743 : (q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) = N3.frac (478293662392984327696875) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt745 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt746 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt747 : (-243156628125 : Int) * (-1967018817945 : Int) * (8393822544760684131909632 : Int) = (478293663229929441703125 : Int) * 3817068566041 * 2199023255552 := rfl
  have hBridge748 : (q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) = N3.frac (478293663229929441703125) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt750 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt751 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt752 : (873022646032861 : Int) * (786571584049 : Int) * (419691127238034206595481600 : Int) = (686694805600716902477434189 : Int) * 763413713208200 * 549755813888 := rfl
  have hBridge753 : (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo) = N3.frac (686694805600716902477434189) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (763413713208200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt755 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt756 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt757 : (873022646032861 : Int) * (393285792025 : Int) * (8393822544760684131909632 : Int) = (13733896112031798502469341 : Int) * 763413713208200 * 274877906944 := rfl
  have hBridge758 : (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi) = N3.frac (13733896112031798502469341) (8393822544760684131909632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt760 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt761 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt762 : ((478293662392984327696875 : Int) * 419691127238034206595481600 + (686694805600716902477434189 : Int) * 8393822544760684131909632) * (419691127238034206595481600 : Int) = (710609488720366118862277939 : Int) * 8393822544760684131909632 * 419691127238034206595481600 := rfl
  have hBridge763 : ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo)) = N3.frac (710609488720366118862277939) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt765 : (8393822544760684131909632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt766 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt767 : ((478293663229929441703125 : Int) * 8393822544760684131909632 + (13733896112031798502469341 : Int) * 8393822544760684131909632) * (4196911272380342065954816 : Int) = (7106094887630863972086233 : Int) * 8393822544760684131909632 * 8393822544760684131909632 := rfl
  have hBridge768 : ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi)) = N3.frac (7106094887630863972086233) (4196911272380342065954816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt796 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt797 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt798 : ((360331117514381938630500243 : Int) * 167876450895213682638192640 - (288590675627126628303543069 : Int) * 209845563619017103297740800) * (839382254476068413190963200 : Int) = (-1628908078105386995714373 : Int) * 209845563619017103297740800 * 167876450895213682638192640 := rfl
  have hBridge799 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))) = N3.frac (-1628908078105386995714373) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt801 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt802 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt803 : ((720662235029661215569845847 : Int) * 839382254476068413190963200 - (1442953378133838464900024623 : Int) * 419691127238034206595481600) * (839382254476068413190963200 : Int) = (-1628908074516033760332929 : Int) * 419691127238034206595481600 * 839382254476068413190963200 := rfl
  have hBridge804 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))) = N3.frac (-1628908074516033760332929) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt806 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7 rfl
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt810 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt811 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt812 : (7 : Int) * (-1628908078105386995714373 : Int) * (26230695452377137912217600000000000000 : Int) = (-3800785515579236323333537 : Int) * 93750000000 * 839382254476068413190963200 := rfl
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)))) = N3.frac (-3800785515579236323333537) (26230695452377137912217600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt815 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt816 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt817 : (7 : Int) * (-1628908074516033760332929 : Int) * (78692086357131413736652800000000000000 : Int) = (-11402356521612236322330503 : Int) * 93750000000 * 839382254476068413190963200 := rfl
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)))) = N3.frac (-11402356521612236322330503) (78692086357131413736652800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt820 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt821 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt822 : ((0 : Int) * 26230695452377137912217600000000000000 + (-3800785515579236323333537 : Int) * 1) * (26230695452377137912217600000000000000 : Int) = (-3800785515579236323333537 : Int) * 1 * 26230695452377137912217600000000000000 := rfl
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) = N3.frac (-3800785515579236323333537) (26230695452377137912217600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt825 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt826 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt827 : ((0 : Int) * 78692086357131413736652800000000000000 + (-11402356521612236322330503 : Int) * 1) * (78692086357131413736652800000000000000 : Int) = (-11402356521612236322330503 : Int) * 1 * 78692086357131413736652800000000000000 := rfl
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) = N3.frac (-11402356521612236322330503) (78692086357131413736652800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt847 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt848 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt849 : ((1442953378133838464900024623 : Int) * 419691127238034206595481600 - (722289926713170575262950741 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (-1626475292502685625876859 : Int) * 839382254476068413190963200 * 419691127238034206595481600 := rfl
  have hBridge850 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))) = N3.frac (-1626475292502685625876859) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt852 : (20984556361901710329774080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt853 : (869826170441521671700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt854 : ((288590675627126628303543069 : Int) * 20984556361901710329774080 - (36114496335613661847705269 : Int) * 167876450895213682638192640) * (869826170441521671700480 : Int) = (-1685466620635577606731 : Int) * 167876450895213682638192640 * 20984556361901710329774080 := rfl
  have hBridge855 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))) = N3.frac (-1685466620635577606731) (869826170441521671700480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt857 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt861 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt862 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt863 : (0 : Int) * (-1626475292502685625876859 : Int) * (1 : Int) = (0 : Int) * 1 * 839382254476068413190963200 := rfl
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt866 : (869826170441521671700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt867 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt868 : (0 : Int) * (-1685466620635577606731 : Int) * (1 : Int) = (0 : Int) * 1 * 869826170441521671700480 := rfl
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt871 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt872 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt873 : ((-3800785515579236323333537 : Int) * 1 + (0 : Int) * 26230695452377137912217600000000000000) * (26230695452377137912217600000000000000 : Int) = (-3800785515579236323333537 : Int) * 26230695452377137912217600000000000000 * 1 := rfl
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) = N3.frac (-3800785515579236323333537) (26230695452377137912217600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt876 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt877 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt878 : ((-11402356521612236322330503 : Int) * 1 + (0 : Int) * 78692086357131413736652800000000000000) * (78692086357131413736652800000000000000 : Int) = (-11402356521612236322330503 : Int) * 78692086357131413736652800000000000000 * 1 := rfl
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) = N3.frac (-11402356521612236322330503) (78692086357131413736652800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (20984556361901710329774080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt898 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt899 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt900 : ((36114496335613661847705269 : Int) * 839382254476068413190963200 - (1446188191642633349670465333 : Int) * 20984556361901710329774080) * (839382254476068413190963200 : Int) = (-1608338218086875762254573 : Int) * 20984556361901710329774080 * 839382254476068413190963200 := rfl
  have hBridge901 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))) = N3.frac (-1608338218086875762254573) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt903 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt904 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt905 : ((722289926713170575262950741 : Int) * 839382254476068413190963200 - (1446188191640765726064337111 : Int) * 419691127238034206595481600) * (839382254476068413190963200 : Int) = (-1608338214424575538435629 : Int) * 419691127238034206595481600 * 839382254476068413190963200 := rfl
  have hBridge906 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))) = N3.frac (-1608338214424575538435629) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt908 : 0 < (15000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14999999999 rfl
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308106253 rfl
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt912 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt913 : (12590733817141026197864448000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt914 : (4308106253 : Int) * (-1608338218086875762254573 : Int) * (12590733817141026197864448000000000000 : Int) = (-6928891934278947168603067319144969 : Int) * 15000000000 * 839382254476068413190963200 := rfl
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)))) = N3.frac (-6928891934278947168603067319144969) (12590733817141026197864448000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt917 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt918 : (4196911272380342065954816000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt919 : (4308106253 : Int) * (-1608338214424575538435629 : Int) * (4196911272380342065954816000000000000 : Int) = (-2309630639500456224668458377629379 : Int) * 15000000000 * 839382254476068413190963200 := rfl
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)))) = N3.frac (-2309630639500456224668458377629379) (4196911272380342065954816000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt922 : (12590733817141026197864448000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt923 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt924 : ((-3800785515579236323333537 : Int) * 12590733817141026197864448000000000000 + (-6928891934278947168603067319144969 : Int) * 26230695452377137912217600000000000000) * (314768345428525654946611200000000000000 : Int) = (-173222298402583105402027518858626669 : Int) * 26230695452377137912217600000000000000 * 12590733817141026197864448000000000000 := rfl
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) = N3.frac (-173222298402583105402027518858626669) (314768345428525654946611200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt927 : (4196911272380342065954816000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt928 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt929 : ((-11402356521612236322330503 : Int) * 4196911272380342065954816000000000000 + (-2309630639500456224668458377629379 : Int) * 78692086357131413736652800000000000000) * (314768345428525654946611200000000000000 : Int) = (-173222298008143642936583323611525437 : Int) * 78692086357131413736652800000000000000 * 4196911272380342065954816000000000000 := rfl
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) = N3.frac (-173222298008143642936583323611525437) (314768345428525654946611200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt949 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt950 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt951 : ((1446188191640765726064337111 : Int) * 104922781809508551648870400 - (180969456362023601908438893 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (-1567459255423089203174033 : Int) * 839382254476068413190963200 * 104922781809508551648870400 := rfl
  have hBridge952 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))) = N3.frac (-1567459255423089203174033) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt954 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt955 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt956 : ((1446188191642633349670465333 : Int) * 419691127238034206595481600 - (723877825428705007756003961 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (-1567459214776665841542589 : Int) * 839382254476068413190963200 * 419691127238034206595481600 := rfl
  have hBridge957 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))) = N3.frac (-1567459214776665841542589) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt959 : 0 < (375000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374999999999 rfl
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206939134529 rfl
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt963 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt964 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt965 : (206939134529 : Int) * (-1567459255423089203174033 : Int) * (314768345428525654946611200000000000000 : Int) = (-324368661726724829428398628786485457 : Int) * 375000000000 * 839382254476068413190963200 := rfl
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)))) = N3.frac (-324368661726724829428398628786485457) (314768345428525654946611200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt968 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt969 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt970 : (206939134529 : Int) * (-1567459214776665841542589 : Int) * (314768345428525654946611200000000000000 : Int) = (-324368653315389157273060821953955581 : Int) * 375000000000 * 839382254476068413190963200 := rfl
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)))) = N3.frac (-324368653315389157273060821953955581) (314768345428525654946611200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt973 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt974 : (52461390904754275824435200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt975 : ((-173222298402583105402027518858626669 : Int) * 314768345428525654946611200000000000000 + (-324368661726724829428398628786485457 : Int) * 314768345428525654946611200000000000000) * (52461390904754275824435200000000000000 : Int) = (-82931826688217989138404357940852021 : Int) * 314768345428525654946611200000000000000 * 314768345428525654946611200000000000000 := rfl
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) = N3.frac (-82931826688217989138404357940852021) (52461390904754275824435200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt978 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt979 : (157384172714262827473305600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt980 : ((-173222298008143642936583323611525437 : Int) * 314768345428525654946611200000000000000 + (-324368653315389157273060821953955581 : Int) * 314768345428525654946611200000000000000) * (157384172714262827473305600000000000000 : Int) = (-248795475661766400104822072782740509 : Int) * 314768345428525654946611200000000000000 * 314768345428525654946611200000000000000 := rfl
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) = N3.frac (-248795475661766400104822072782740509) (157384172714262827473305600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1000 : (33575290179042736527638528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1001 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1002 : ((723877825428705007756003961 : Int) * 33575290179042736527638528 - (57969960678400208416697955 : Int) * 419691127238034206595481600) * (839382254476068413190963200 : Int) = (-1493366102595194905440953 : Int) * 419691127238034206595481600 * 33575290179042736527638528 := rfl
  have hBridge1003 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))) = N3.frac (-1493366102595194905440953) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1005 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1006 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1007 : ((180969456362023601908438893 : Int) * 839382254476068413190963200 - (1449249016958210533799758153 : Int) * 104922781809508551648870400) * (839382254476068413190963200 : Int) = (-1493366062021718532247009 : Int) * 104922781809508551648870400 * 839382254476068413190963200 := rfl
  have hBridge1008 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))) = N3.frac (-1493366062021718532247009) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1010 : 0 < (7500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7499999999 rfl
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5217083837 rfl
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1014 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1015 : (6295366908570513098932224000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1016 : (5217083837 : Int) * (-1493366102595194905440953 : Int) * (6295366908570513098932224000000000000 : Int) = (-7791016156573075095040739254176661 : Int) * 7500000000 * 839382254476068413190963200 := rfl
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)))) = N3.frac (-7791016156573075095040739254176661) (6295366908570513098932224000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1019 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1020 : (6295366908570513098932224000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1021 : (5217083837 : Int) * (-1493366062021718532247009 : Int) * (6295366908570513098932224000000000000 : Int) = (-7791015944897847297549233945493533 : Int) * 7500000000 * 839382254476068413190963200 := rfl
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)))) = N3.frac (-7791015944897847297549233945493533) (6295366908570513098932224000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (52461390904754275824435200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1024 : (6295366908570513098932224000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1025 : (39346043178565706868326400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1026 : ((-82931826688217989138404357940852021 : Int) * 6295366908570513098932224000000000000 + (-7791016156573075095040739254176661 : Int) * 52461390904754275824435200000000000000) * (39346043178565706868326400000000000000 : Int) = (-110892720994745211197807888794243147 : Int) * 52461390904754275824435200000000000000 * 6295366908570513098932224000000000000 := rfl
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) = N3.frac (-110892720994745211197807888794243147) (39346043178565706868326400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (157384172714262827473305600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1029 : (6295366908570513098932224000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1030 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1031 : ((-248795475661766400104822072782740509 : Int) * 6295366908570513098932224000000000000 + (-7791015944897847297549233945493533 : Int) * 157384172714262827473305600000000000000) * (78692086357131413736652800000000000000 : Int) = (-221785437142106291271776460710039417 : Int) * 157384172714262827473305600000000000000 * 6295366908570513098932224000000000000 := rfl
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) = N3.frac (-221785437142106291271776460710039417) (78692086357131413736652800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1051 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1052 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1053 : ((1449249016958210533799758153 : Int) * 104922781809508551648870400 - (181327392264543992219094619 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (-1370121158141403952998799 : Int) * 839382254476068413190963200 * 104922781809508551648870400 := rfl
  have hBridge1054 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))) = N3.frac (-1370121158141403952998799) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (33575290179042736527638528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1056 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1057 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1058 : ((57969960678400208416697955 : Int) * 83938225447606841319096320 - (145061913811455726113506623 : Int) * 33575290179042736527638528) * (167876450895213682638192640 : Int) = (-274024230910410143523471 : Int) * 33575290179042736527638528 * 83938225447606841319096320 := rfl
  have hBridge1059 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))) = N3.frac (-274024230910410143523471) (167876450895213682638192640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1061 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80414701531 rfl
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1065 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1066 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1067 : (80414701531 : Int) * (-1370121158141403952998799 : Int) * (78692086357131413736652800000000000000 : Int) = (-110177883993249049573701973986461269 : Int) * 93750000000 * 839382254476068413190963200 := rfl
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)))) = N3.frac (-110177883993249049573701973986461269) (78692086357131413736652800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1070 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1071 : (5246139090475427582443520000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1072 : (80414701531 : Int) * (-274024230910410143523471 : Int) * (5246139090475427582443520000000000000 : Int) = (-7345192246974152030744931052711367 : Int) * 93750000000 * 167876450895213682638192640 := rfl
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)))) = N3.frac (-7345192246974152030744931052711367) (5246139090475427582443520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (39346043178565706868326400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1075 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1076 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1077 : ((-110892720994745211197807888794243147 : Int) * 78692086357131413736652800000000000000 + (-110177883993249049573701973986461269 : Int) * 39346043178565706868326400000000000000) * (26230695452377137912217600000000000000 : Int) = (-110654441994246490656439250524982521 : Int) * 39346043178565706868326400000000000000 * 78692086357131413736652800000000000000 := rfl
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))))) = N3.frac (-110654441994246490656439250524982521) (26230695452377137912217600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1080 : (5246139090475427582443520000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1081 : (39346043178565706868326400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1082 : ((-221785437142106291271776460710039417 : Int) * 5246139090475427582443520000000000000 + (-7345192246974152030744931052711367 : Int) * 78692086357131413736652800000000000000) * (39346043178565706868326400000000000000 : Int) = (-165981660423359285866475213250354961 : Int) * 78692086357131413736652800000000000000 * 5246139090475427582443520000000000000 := rfl
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))))) = N3.frac (-165981660423359285866475213250354961) (39346043178565706868326400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1102 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1103 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1104 : ((145061913811455726113506623 : Int) * 839382254476068413190963200 - (1451791946506072821939580663 : Int) * 83938225447606841319096320) * (839382254476068413190963200 : Int) = (-1172808391515560804514433 : Int) * 83938225447606841319096320 * 839382254476068413190963200 := rfl
  have hBridge1105 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi))) = N3.frac (-1172808391515560804514433) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1107 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1108 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1109 : ((181327392264543992219094619 : Int) * 839382254476068413190963200 - (1451791946504253829659077441 : Int) * 104922781809508551648870400) * (839382254476068413190963200 : Int) = (-1172808387901891906320489 : Int) * 104922781809508551648870400 * 839382254476068413190963200 := rfl
  have hBridge1110 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo))) = N3.frac (-1172808387901891906320489) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1112 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1116 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1117 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1118 : (93749999999 : Int) * (-1172808391515560804514433 : Int) * (78692086357131413736652800000000000000 : Int) = (-109950786703411017031712532945485567 : Int) * 93750000000 * 839382254476068413190963200 := rfl
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)))) = N3.frac (-109950786703411017031712532945485567) (78692086357131413736652800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1121 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1122 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1123 : (93749999999 : Int) * (-1172808387901891906320489 : Int) * (26230695452377137912217600000000000000 : Int) = (-36650262121543185943214650614559837 : Int) * 93750000000 * 839382254476068413190963200 := rfl
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)))) = N3.frac (-36650262121543185943214650614559837) (26230695452377137912217600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1126 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1127 : (7869208635713141373665280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1128 : ((-110654441994246490656439250524982521 : Int) * 78692086357131413736652800000000000000 + (-109950786703411017031712532945485567 : Int) * 26230695452377137912217600000000000000) * (7869208635713141373665280000000000000 : Int) = (-44191411268615048900103028452043313 : Int) * 26230695452377137912217600000000000000 * 78692086357131413736652800000000000000 := rfl
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi))))) = N3.frac (-44191411268615048900103028452043313) (7869208635713141373665280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (39346043178565706868326400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1131 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1132 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1133 : ((-165981660423359285866475213250354961 : Int) * 26230695452377137912217600000000000000 + (-36650262121543185943214650614559837 : Int) * 39346043178565706868326400000000000000) * (78692086357131413736652800000000000000 : Int) = (-441914107211348129562594378344389433 : Int) * 39346043178565706868326400000000000000 * 26230695452377137912217600000000000000 := rfl
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo))))) = N3.frac (-441914107211348129562594378344389433) (78692086357131413736652800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1153 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1154 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1155 : ((1451791946504253829659077441 : Int) * 167876450895213682638192640 - (290530628359586265286914913 : Int) * 839382254476068413190963200) * (209845563619017103297740800 : Int) = (-215298823419374193874281 : Int) * 839382254476068413190963200 * 167876450895213682638192640 := rfl
  have hBridge1156 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))) = N3.frac (-215298823419374193874281) (209845563619017103297740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1158 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1159 : (5246139090475427582443520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1160 : ((1451791946506072821939580663 : Int) * 839382254476068413190963200 - (1452653141712126034799696343 : Int) * 839382254476068413190963200) * (5246139090475427582443520 : Int) = (-5382470037832580375723 : Int) * 839382254476068413190963200 * 839382254476068413190963200 := rfl
  have hBridge1161 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))) = N3.frac (-5382470037832580375723) (5246139090475427582443520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1163 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1167 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1168 : (6557673863094284478054400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1169 : (93749999999 : Int) * (-215298823419374193874281 : Int) * (6557673863094284478054400000000000000 : Int) = (-6728088231783677284098156518708573 : Int) * 93750000000 * 209845563619017103297740800 := rfl
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi)))) = N3.frac (-6728088231783677284098156518708573) (6557673863094284478054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1172 : (5246139090475427582443520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1173 : (491825539732071335854080000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1174 : (93749999999 : Int) * (-5382470037832580375723 : Int) * (491825539732071335854080000000000000 : Int) = (-504606566041421940186198669624277 : Int) * 93750000000 * 5246139090475427582443520 := rfl
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo)))) = N3.frac (-504606566041421940186198669624277) (491825539732071335854080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (7869208635713141373665280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1177 : (6557673863094284478054400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1178 : (39346043178565706868326400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1179 : ((-44191411268615048900103028452043313 : Int) * 6557673863094284478054400000000000000 + (-6728088231783677284098156518708573 : Int) * 7869208635713141373665280000000000000) * (39346043178565706868326400000000000000 : Int) = (-261325585733777308205104081372468003 : Int) * 7869208635713141373665280000000000000 * 6557673863094284478054400000000000000 := rfl
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))))) = N3.frac (-261325585733777308205104081372468003) (39346043178565706868326400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (78692086357131413736652800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1182 : (491825539732071335854080000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1183 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1184 : ((-441914107211348129562594378344389433 : Int) * 491825539732071335854080000000000000 + (-504606566041421940186198669624277 : Int) * 78692086357131413736652800000000000000) * (26230695452377137912217600000000000000 : Int) = (-174217052592658546664128721828091251 : Int) * 78692086357131413736652800000000000000 * 491825539732071335854080000000000000 := rfl
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))))) = N3.frac (-174217052592658546664128721828091251) (26230695452377137912217600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1204 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1205 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1206 : ((1420935443131889223962624561 : Int) * 419691127238034206595481600 - (715961162805582983803200621 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (-10986882479276743643776681 : Int) * 839382254476068413190963200 * 419691127238034206595481600 := rfl
  have hBridge1207 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi))) = N3.frac (-10986882479276743643776681) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1209 : (41969112723803420659548160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1210 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1211 : ((1420935443133683900580315283 : Int) * 41969112723803420659548160 - (71596116280469780332576151 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (-10986882475711706071207737 : Int) * 839382254476068413190963200 * 41969112723803420659548160 := rfl
  have hBridge1212 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo))) = N3.frac (-10986882475711706071207737) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1214 : 0 < (187500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187499999999 rfl
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145909140791 rfl
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1218 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1219 : (157384172714262827473305600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1220 : (145909140791 : Int) * (-10986882479276743643776681 : Int) * (157384172714262827473305600000000000000 : Int) = (-1603086582522961528171826098991694671 : Int) * 187500000000 * 839382254476068413190963200 := rfl
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)))) = N3.frac (-1603086582522961528171826098991694671) (157384172714262827473305600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1223 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1224 : (52461390904754275824435200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1225 : (145909140791 : Int) * (-10986882475711706071207737 : Int) * (52461390904754275824435200000000000000 : Int) = (-534362194000929986356886389780499989 : Int) * 187500000000 * 839382254476068413190963200 := rfl
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)))) = N3.frac (-534362194000929986356886389780499989) (52461390904754275824435200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1228 : (157384172714262827473305600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1229 : (157384172714262827473305600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1230 : ((0 : Int) * 157384172714262827473305600000000000000 + (-1603086582522961528171826098991694671 : Int) * 1) * (157384172714262827473305600000000000000 : Int) = (-1603086582522961528171826098991694671 : Int) * 1 * 157384172714262827473305600000000000000 := rfl
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi))))) = N3.frac (-1603086582522961528171826098991694671) (157384172714262827473305600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1233 : (52461390904754275824435200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1234 : (52461390904754275824435200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1235 : ((0 : Int) * 52461390904754275824435200000000000000 + (-534362194000929986356886389780499989 : Int) * 1) * (52461390904754275824435200000000000000 : Int) = (-534362194000929986356886389780499989 : Int) * 1 * 52461390904754275824435200000000000000 := rfl
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo))))) = N3.frac (-534362194000929986356886389780499989) (52461390904754275824435200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1255 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1256 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1257 : ((141160510982778884946363787 : Int) * 839382254476068413190963200 - (1420935443133683900580315283 : Int) * 83938225447606841319096320) * (839382254476068413190963200 : Int) = (-9330333305895051116677413 : Int) * 83938225447606841319096320 * 839382254476068413190963200 := rfl
  have hBridge1258 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi))) = N3.frac (-9330333305895051116677413) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1260 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1261 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1262 : ((176450638728825597989931699 : Int) * 839382254476068413190963200 - (1420935443131889223962624561 : Int) * 104922781809508551648870400) * (839382254476068413190963200 : Int) = (-9330333301284440043170969 : Int) * 104922781809508551648870400 * 839382254476068413190963200 := rfl
  have hBridge1263 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo))) = N3.frac (-9330333301284440043170969) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1265 : 0 < (300000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299999999999 rfl
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65207867581 rfl
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1269 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1270 : (83938225447606841319096320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1271 : (65207867581 : Int) * (-9330333305895051116677413 : Int) * (83938225447606841319096320000000000000 : Int) = (-202803712899132819966508975865882651 : Int) * 300000000000 * 839382254476068413190963200 := rfl
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)))) = N3.frac (-202803712899132819966508975865882651) (83938225447606841319096320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1274 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1275 : (251814676342820523957288960000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1276 : (65207867581 : Int) * (-9330333301284440043170969 : Int) * (251814676342820523957288960000000000000 : Int) = (-608411138396750343550826469895455989 : Int) * 300000000000 * 839382254476068413190963200 := rfl
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)))) = N3.frac (-608411138396750343550826469895455989) (251814676342820523957288960000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (157384172714262827473305600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1279 : (83938225447606841319096320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1280 : (1259073381714102619786444800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1281 : ((-1603086582522961528171826098991694671 : Int) * 83938225447606841319096320000000000000 + (-202803712899132819966508975865882651 : Int) * 157384172714262827473305600000000000000) * (1259073381714102619786444800000000000000 : Int) = (-15866748353670684524872243429921797133 : Int) * 157384172714262827473305600000000000000 * 83938225447606841319096320000000000000 := rfl
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi))))) = N3.frac (-15866748353670684524872243429921797133) (1259073381714102619786444800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (52461390904754275824435200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1284 : (251814676342820523957288960000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1285 : (1259073381714102619786444800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1286 : ((-534362194000929986356886389780499989 : Int) * 251814676342820523957288960000000000000 + (-608411138396750343550826469895455989 : Int) * 52461390904754275824435200000000000000) * (1259073381714102619786444800000000000000 : Int) = (-15866748348006071390319405704209279681 : Int) * 52461390904754275824435200000000000000 * 251814676342820523957288960000000000000 := rfl
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo))))) = N3.frac (-15866748348006071390319405704209279681) (1259073381714102619786444800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1306 : (104922781809508551648870400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1307 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1308 : ((1403575629939829354346323919 : Int) * 104922781809508551648870400 - (176450638728825597989931699 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (-8029479890775429573129673 : Int) * 839382254476068413190963200 * 104922781809508551648870400 := rfl
  have hBridge1309 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi))) = N3.frac (-8029479890775429573129673) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1311 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1312 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1313 : ((1403575629941624030964014641 : Int) * 83938225447606841319096320 - (141160510982778884946363787 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (-8029479886164818499623229 : Int) * 839382254476068413190963200 * 83938225447606841319096320 := rfl
  have hBridge1314 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo))) = N3.frac (-8029479886164818499623229) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1316 : 0 < (500000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499999999999 rfl
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2229178589 rfl
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1320 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1321 : (419691127238034206595481600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1322 : (2229178589 : Int) * (-8029479890775429573129673 : Int) * (419691127238034206595481600000000000000 : Int) = (-17899144653322646211698076772171397 : Int) * 500000000000 * 839382254476068413190963200 := rfl
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)))) = N3.frac (-17899144653322646211698076772171397) (419691127238034206595481600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1325 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1326 : (419691127238034206595481600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1327 : (2229178589 : Int) * (-8029479886164818499623229 : Int) * (419691127238034206595481600000000000000 : Int) = (-17899144643044770724431206653843881 : Int) * 500000000000 * 839382254476068413190963200 := rfl
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)))) = N3.frac (-17899144643044770724431206653843881) (419691127238034206595481600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (1259073381714102619786444800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1330 : (419691127238034206595481600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1331 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1332 : ((-15866748353670684524872243429921797133 : Int) * 419691127238034206595481600000000000000 + (-17899144653322646211698076772171397 : Int) * 1259073381714102619786444800000000000000) * (314768345428525654946611200000000000000 : Int) = (-3980111446907663115876834415059577831 : Int) * 1259073381714102619786444800000000000000 * 419691127238034206595481600000000000000 := rfl
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi))))) = N3.frac (-3980111446907663115876834415059577831) (314768345428525654946611200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (1259073381714102619786444800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1335 : (419691127238034206595481600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1336 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1337 : ((-15866748348006071390319405704209279681 : Int) * 419691127238034206595481600000000000000 + (-17899144643044770724431206653843881 : Int) * 1259073381714102619786444800000000000000) * (314768345428525654946611200000000000000 : Int) = (-3980111445483801425623174831042702831 : Int) * 1259073381714102619786444800000000000000 * 419691127238034206595481600000000000000 := rfl
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo))))) = N3.frac (-3980111445483801425623174831042702831) (314768345428525654946611200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1357 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1358 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1359 : ((1396554021184390173773050671 : Int) * 839382254476068413190963200 - (1403575629941624030964014641 : Int) * 839382254476068413190963200) * (83938225447606841319096320 : Int) = (-702160875723385719096397 : Int) * 839382254476068413190963200 * 839382254476068413190963200 := rfl
  have hBridge1360 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi))) = N3.frac (-702160875723385719096397) (83938225447606841319096320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1362 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1363 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1364 : ((1396554021187716737147928893 : Int) * 839382254476068413190963200 - (1403575629939829354346323919 : Int) * 839382254476068413190963200) * (419691127238034206595481600 : Int) = (-3510804376056308599197513 : Int) * 839382254476068413190963200 * 839382254476068413190963200 := rfl
  have hBridge1365 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo))) = N3.frac (-3510804376056308599197513) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1367 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1371 : (83938225447606841319096320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1372 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1373 : (0 : Int) * (-702160875723385719096397 : Int) * (1 : Int) = (0 : Int) * 1 * 83938225447606841319096320 := rfl
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1376 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1377 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1378 : (0 : Int) * (-3510804376056308599197513 : Int) * (1 : Int) = (0 : Int) * 1 * 419691127238034206595481600 := rfl
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1381 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1382 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1383 : ((-3980111446907663115876834415059577831 : Int) * 1 + (0 : Int) * 314768345428525654946611200000000000000) * (314768345428525654946611200000000000000 : Int) = (-3980111446907663115876834415059577831 : Int) * 314768345428525654946611200000000000000 * 1 := rfl
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi))))) = N3.frac (-3980111446907663115876834415059577831) (314768345428525654946611200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1386 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1387 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1388 : ((-3980111445483801425623174831042702831 : Int) * 1 + (0 : Int) * 314768345428525654946611200000000000000) * (314768345428525654946611200000000000000 : Int) = (-3980111445483801425623174831042702831 : Int) * 314768345428525654946611200000000000000 * 1 := rfl
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo))))) = N3.frac (-3980111445483801425623174831042702831) (314768345428525654946611200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1391 : (167876450895213682638192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1392 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1393 : ((360331117514381938630500243 : Int) * 167876450895213682638192640 - (290530628359586265286914913 : Int) * 209845563619017103297740800) * (839382254476068413190963200 : Int) = (-11328671740403571912573593 : Int) * 209845563619017103297740800 * 167876450895213682638192640 := rfl
  have hBridge1394 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))) = N3.frac (-11328671740403571912573593) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1396 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1397 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1398 : ((720662235029661215569845847 : Int) * 839382254476068413190963200 - (1452653141712126034799696343 : Int) * 419691127238034206595481600) * (839382254476068413190963200 : Int) = (-11328671652803603660004649 : Int) * 419691127238034206595481600 * 839382254476068413190963200 := rfl
  have hBridge1399 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))) = N3.frac (-11328671652803603660004649) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1401 : (4196911272380342065954816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1402 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1403 : ((719049771037204537851509581 : Int) * 4196911272380342065954816 - (7106094887630863972086233 : Int) * 419691127238034206595481600) * (419691127238034206595481600 : Int) = (8440282274118140642886281 : Int) * 419691127238034206595481600 * 4196911272380342065954816 := rfl
  have hBridge1404 : (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi))) = N3.frac (8440282274118140642886281) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (26230695452377137912217600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1406 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1407 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1408 : ((44940610690043218390617887 : Int) * 419691127238034206595481600 - (710609488720366118862277939 : Int) * 26230695452377137912217600) * (419691127238034206595481600 : Int) = (8440282320325375387608253 : Int) * 26230695452377137912217600 * 419691127238034206595481600 := rfl
  have hBridge1409 : (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo))) = N3.frac (8440282320325375387608253) (419691127238034206595481600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1411 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1412 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1413 : ((-11328671740403571912573593 : Int) * 419691127238034206595481600 + (8440282274118140642886281 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (5551892807832709373198969 : Int) * 839382254476068413190963200 * 419691127238034206595481600 := rfl
  have hBridge1414 : ((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi)))) = N3.frac (5551892807832709373198969) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1416 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1417 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1418 : ((-11328671652803603660004649 : Int) * 419691127238034206595481600 + (8440282320325375387608253 : Int) * 839382254476068413190963200) * (839382254476068413190963200 : Int) = (5551892987847147115211857 : Int) * 839382254476068413190963200 * 419691127238034206595481600 := rfl
  have hBridge1419 : ((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo)))) = N3.frac (5551892987847147115211857) (839382254476068413190963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1422 : (80049729774100152320000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1423 : (-243156628125 : Int) * (157148464642155793327314923 : Int) * (80049729774100152320000000000000000 : Int) = (-12227741048770363979649366763735683 : Int) * 3817068566041 * 65536000000000000000000000 := rfl
  have hBridge1424 : (q11EdgeS000G032082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-12227741048770363979649366763735683) (80049729774100152320000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1427 : (640397838192801218560000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1428 : (-243156628125 : Int) * (1257187716482548928405104471 : Int) * (640397838192801218560000000000000000 : Int) = (-97821928339220826507621515906150991 : Int) * 3817068566041 * 524288000000000000000000000 := rfl
  have hBridge1429 : (q11EdgeS000G032082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-97821928339220826507621515906150991) (640397838192801218560000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (41969112723803420659548160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1431 : (26230695452377137912217600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1432 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1433 : ((71596116280469780332576151 : Int) * 26230695452377137912217600 - (44940610690043218390617887 : Int) * 41969112723803420659548160) * (209845563619017103297740800 : Int) = (-1544304117996845462062341 : Int) * 41969112723803420659548160 * 26230695452377137912217600 := rfl
  have hBridge1434 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi))) = N3.frac (-1544304117996845462062341) (209845563619017103297740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1436 : (419691127238034206595481600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1437 : (2623069545237713791221760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1438 : ((715961162805582983803200621 : Int) * 419691127238034206595481600 - (719049771037204537851509581 : Int) * 419691127238034206595481600) * (2623069545237713791221760 : Int) = (-19303801447634712801931 : Int) * 419691127238034206595481600 * 419691127238034206595481600 := rfl
  have hBridge1439 : (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo))) = N3.frac (-19303801447634712801931) (2623069545237713791221760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (80049729774100152320000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1441 : (209845563619017103297740800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1442 : (1280795676385602437120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1443 : ((-12227741048770363979649366763735683 : Int) * 209845563619017103297740800 + (-1544304117996845462062341 : Int) * 80049729774100152320000000000000000) * (1280795676385602437120000000000000000 : Int) = (-205069541094271413652797711237349053 : Int) * 80049729774100152320000000000000000 * 209845563619017103297740800 := rfl
  have hBridge1444 : ((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)))) = N3.frac (-205069541094271413652797711237349053) (1280795676385602437120000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (640397838192801218560000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1446 : (2623069545237713791221760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1447 : (640397838192801218560000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1448 : ((-97821928339220826507621515906150991 : Int) * 2623069545237713791221760 + (-19303801447634712801931 : Int) * 640397838192801218560000000000000000) * (640397838192801218560000000000000000 : Int) = (-102534770489522270062780451453025991 : Int) * 640397838192801218560000000000000000 * 2623069545237713791221760 := rfl
  have hBridge1449 : ((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)))) = N3.frac (-102534770489522270062780451453025991) (640397838192801218560000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (1280795676385602437120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1451 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1452 : (1280795676385602437120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1453 : ((-205069541094271413652797711237349053 : Int) * 1 + (0 : Int) * 1280795676385602437120000000000000000) * (1280795676385602437120000000000000000 : Int) = (-205069541094271413652797711237349053 : Int) * 1280795676385602437120000000000000000 * 1 := rfl
  have hBridge1454 : (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)))) + (0 : Rat)) = N3.frac (-205069541094271413652797711237349053) (1280795676385602437120000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (640397838192801218560000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1456 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1457 : (640397838192801218560000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1458 : ((-102534770489522270062780451453025991 : Int) * 1 + (0 : Int) * 640397838192801218560000000000000000) * (640397838192801218560000000000000000 : Int) = (-102534770489522270062780451453025991 : Int) * 640397838192801218560000000000000000 * 1 := rfl
  have hBridge1459 : (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)))) + (0 : Rat)) = N3.frac (-102534770489522270062780451453025991) (640397838192801218560000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1461 : (640397838192801218560000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1462 : (5123182705542409748480000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1463 : ((5551892807832709373198969 : Int) * 640397838192801218560000000000000000 - (-102534770489522270062780451453025991 : Int) * 839382254476068413190963200) * (5123182705542409748480000000000000000 : Int) = (854164228417110224547647475149598553 : Int) * 839382254476068413190963200 * 640397838192801218560000000000000000 := rfl
  have hBridge1464 : (((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)))) + (0 : Rat))) = N3.frac (854164228417110224547647475149598553) (5123182705542409748480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (839382254476068413190963200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1466 : (1280795676385602437120000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1467 : (5123182705542409748480000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1468 : ((5551892987847147115211857 : Int) * 1280795676385602437120000000000000000 - (-205069541094271413652797711237349053 : Int) * 839382254476068413190963200) * (5123182705542409748480000000000000000 : Int) = (854164229976738652140560089334161837 : Int) * 839382254476068413190963200 * 1280795676385602437120000000000000000 := rfl
  have hBridge1469 : (((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)))) + (0 : Rat))) = N3.frac (854164229976738652140560089334161837) (5123182705542409748480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1471 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1475 : (39346043178565706868326400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1476 : (19673021589282853434163200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1477 : (2 : Int) * (-261325585733777308205104081372468003 : Int) * (19673021589282853434163200000000000000 : Int) = (-261325585733777308205104081372468003 : Int) * 1 * 39346043178565706868326400000000000000 := rfl
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi)))))) = N3.frac (-261325585733777308205104081372468003) (19673021589282853434163200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1480 : (26230695452377137912217600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1481 : (13115347726188568956108800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1482 : (2 : Int) * (-174217052592658546664128721828091251 : Int) * (13115347726188568956108800000000000000 : Int) = (-174217052592658546664128721828091251 : Int) * 1 * 26230695452377137912217600000000000000 := rfl
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo)))))) = N3.frac (-174217052592658546664128721828091251) (13115347726188568956108800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (5123182705542409748480000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1485 : (13115347726188568956108800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1486 : (327883693154714223902720000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1487 : ((854164228417110224547647475149598553 : Int) * 13115347726188568956108800000000000000 - (-174217052592658546664128721828091251 : Int) * 5123182705542409748480000000000000000) * (327883693154714223902720000000000000000 : Int) = (59021936933511518037652656455276588667 : Int) * 5123182705542409748480000000000000000 * 13115347726188568956108800000000000000 := rfl
  have hBridge1488 : ((((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))))))) = N3.frac (59021936933511518037652656455276588667) (327883693154714223902720000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (5123182705542409748480000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1490 : (19673021589282853434163200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1491 : (491825539732071335854080000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1492 : ((854164229976738652140560089334161837 : Int) * 19673021589282853434163200000000000000 - (-261325585733777308205104081372468003 : Int) * 5123182705542409748480000000000000000) * (491825539732071335854080000000000000000 : Int) = (88532905721111343310621370610391236427 : Int) * 5123182705542409748480000000000000000 * 19673021589282853434163200000000000000 := rfl
  have hBridge1493 : ((((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))))))) = N3.frac (88532905721111343310621370610391236427) (491825539732071335854080000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (327883693154714223902720000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1495 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1496 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1497 : ((59021936933511518037652656455276588667 : Int) * 314768345428525654946611200000000000000 - (-3980111445483801425623174831042702831 : Int) * 327883693154714223902720000000000000000) * (7869208635713141373665280000000000000000 : Int) = (1516029272541371468544243125702705698783 : Int) * 327883693154714223902720000000000000000 * 314768345428525654946611200000000000000 := rfl
  have hBridge1498 : (((((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)))))) = N3.frac (1516029272541371468544243125702705698783) (7869208635713141373665280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (491825539732071335854080000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1500 : (314768345428525654946611200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1501 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1502 : ((88532905721111343310621370610391236427 : Int) * 314768345428525654946611200000000000000 - (-3980111446907663115876834415059577831 : Int) * 491825539732071335854080000000000000000) * (7869208635713141373665280000000000000000 : Int) = (1516029277710473070866862790142749228607 : Int) * 491825539732071335854080000000000000000 * 314768345428525654946611200000000000000 := rfl
  have hBridge1503 : (((((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)))))) = N3.frac (1516029277710473070866862790142749228607) (7869208635713141373665280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1505 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1506 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1507 : (2 : Int) * (19667375285 : Int) * (137438953472 : Int) = (19667375285 : Int) * 1 * 274877906944 := rfl
  have hBridge1508 : ((2 : Rat) * q11LiteralS000G032082FS48.d.lo) = N3.frac (19667375285) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1510 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1511 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1512 : (2 : Int) * (78669502267 : Int) * (549755813888 : Int) = (78669502267 : Int) * 1 * 1099511627776 := rfl
  have hBridge1513 : ((2 : Rat) * q11LiteralS000G032082FS48.d.hi) = N3.frac (78669502267) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1515 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1516 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1517 : ((1516029272541371468544243125702705698783 : Int) * 549755813888 - (78669502267 : Int) * 7869208635713141373665280000000000000000) * (7869208635713141373665280000000000000000 : Int) = (389953456755908135863191875702705698783 : Int) * 7869208635713141373665280000000000000000 * 549755813888 := rfl
  have hBridge1518 : ((((((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS000G032082FS48.d.hi)) = N3.frac (389953456755908135863191875702705698783) (7869208635713141373665280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1520 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1521 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1522 : ((1516029277710473070866862790142749228607 : Int) * 137438953472 - (19667375285 : Int) * 7869208635713141373665280000000000000000) * (7869208635713141373665280000000000000000 : Int) = (389953478056895765416587790142749228607 : Int) * 7869208635713141373665280000000000000000 * 137438953472 := rfl
  have hBridge1523 : ((((((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS000G032082FS48.d.lo)) = N3.frac (389953478056895765416587790142749228607) (7869208635713141373665280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS000G032082D.lo = N3.frac (389953456755908135863191875702705698783) (7869208635713141373665280000000000000000) := rfl
  have hBridge1525 : q11EdgeS000G032082D.hi = N3.frac (389953478056895765416587790142749228607) (7869208635713141373665280000000000000000) := rfl
  have hInt1526 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1527 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1528 : (389953456755908135863191875702705698783 : Int) * 7869208635713141373665280000000000000000 = (389953456755908135863191875702705698783 : Int) * 7869208635713141373665280000000000000000 := rfl
  have hBridge1529 : ((((((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.hi)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS000G032082FS48.d.hi)) = q11EdgeS000G032082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1531 : (7869208635713141373665280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1532 : (389953478056895765416587790142749228607 : Int) * 7869208635713141373665280000000000000000 = (389953478056895765416587790142749228607 : Int) * 7869208635713141373665280000000000000000 := rfl
  have hBridge1533 : ((((((((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.hi)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.lo))) + (((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E2.l.hi) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E2.a.lo)))) - (((q11EdgeS000G032082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * q11EdgeS000G032082E0.l.lo) + (q11EdgeS000G032082Yp * q11EdgeS000G032082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 0 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 0 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 5 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 5 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 6 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 6 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 7 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 7 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082PE.getD 8 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 0 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 1 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 2 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 4 dflt).l.hi) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 4 dflt).a.lo)) - ((q11EdgeS000G032082Xp * (q11EdgeS000G032082FE.getD 3 dflt).l.lo) + (q11EdgeS000G032082Yp * (q11EdgeS000G032082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS000G032082FS48.d.lo)) = q11EdgeS000G032082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS000G032082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS000G032082C q11LiteralS000G032082S = q11EdgeS000G032082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS000G032082C q11LiteralS000G032082S q11EdgeS000G032082X q11EdgeS000G032082Y q11EdgeS000G032082PE q11EdgeS000G032082FE q11EdgeS000G032082E0 q11EdgeS000G032082E2 q11LiteralS000G032082FS48 q11EdgeS000G032082W
    q11EdgeS000G032082X_exact q11EdgeS000G032082Y_exact q11EdgeS000G032082PE_exact q11EdgeS000G032082FE_exact q11EdgeS000G032082E0_exact q11EdgeS000G032082E2_exact q11LiteralS000G032082FS48_exact q11EdgeS000G032082WCore_exact
theorem q11EdgeS000G032082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS000G032082C q11LiteralS000G032082S = (q11EdgeS000G032082W, q11EdgeS000G032082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS000G032082C q11LiteralS000G032082S q11EdgeS000G032082X q11EdgeS000G032082Y q11EdgeS000G032082Xp q11EdgeS000G032082Yp q11EdgeS000G032082PE q11EdgeS000G032082FE q11EdgeS000G032082E0 q11EdgeS000G032082E2 q11LiteralS000G032082FS48 q11EdgeS000G032082W q11EdgeS000G032082D
    q11EdgeS000G032082X_exact q11EdgeS000G032082Y_exact q11EdgeS000G032082Xp_exact q11EdgeS000G032082Yp_exact q11EdgeS000G032082PE_exact q11EdgeS000G032082FE_exact q11EdgeS000G032082E0_exact q11EdgeS000G032082E2_exact q11LiteralS000G032082FS48_exact q11EdgeS000G032082WCore_exact q11EdgeS000G032082DCore_exact
def q11EdgeS000G032082TAtanMagnitude : Rat := ((48696 : Rat) / 1953125)
def q11EdgeS000G032082TAtanReduced : Rat := ((48696 : Rat) / 1953125)
def q11EdgeS000G032082TAtanRatio : Rat := ((48696 : Rat) / 1953125)
def q11EdgeS000G032082TAtanDown : Rat := ((27413410931 : Rat) / 1099511627776)
def q11EdgeS000G032082TAtanUp : Rat := ((6853352733 : Rat) / 274877906944)
def q11EdgeS000G032082TAtanIndex : Nat := 0
theorem q11EdgeS000G032082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS000G032082T = q11EdgeS000G032082TAtanMagnitude := by
  have hBridge1 : q11LiteralS000G032082T = N3.frac (48696) (1953125) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt5 : (0 : Int) * 1953125 ≤ (48696 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48696 rfl
  have hBridge6 : (0 : Rat) ≤ q11LiteralS000G032082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082TAtanMagnitude = N3.frac (48696) (1953125) := rfl
  have hInt8 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48696 : Int) * 1953125 = (48696 : Int) * 1953125 := rfl
  have hBridge11 : q11LiteralS000G032082T = q11EdgeS000G032082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS000G032082TAtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082TAtanMagnitude = q11EdgeS000G032082TAtanReduced := by
  have hBridge1 : q11EdgeS000G032082TAtanMagnitude = N3.frac (48696) (1953125) := rfl
  have hBridge2 : q11EdgeS000G032082TAtanReduced = N3.frac (48696) (1953125) := rfl
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : (48696 : Int) * 1 ≤ (1 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1904429 rfl
  have hBridge7 : q11EdgeS000G032082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS000G032082TAtanMagnitude) = q11EdgeS000G032082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS000G032082TAtanMagnitude) = N3.frac (48696) (1953125) := hBridge8.trans hBridge1
  have hInt10 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48696 : Int) * 1953125 = (48696 : Int) * 1953125 := rfl
  have hBridge13 : (q11AtanPArg082 q11EdgeS000G032082TAtanMagnitude) = q11EdgeS000G032082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G032082TAtanIndex_exact : atIdx q11EdgeS000G032082TAtanReduced = q11EdgeS000G032082TAtanIndex := by
  have hBridge1 : q11EdgeS000G032082TAtanReduced = N3.frac (48696) (1953125) := rfl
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
  have hInt28 : (48696 : Int) * 8 < (1 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563556 rfl
  have hBridge29 : q11EdgeS000G032082TAtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt26 hInt27 hInt28
  simp only [atIdx, if_pos hBridge29, q11EdgeS000G032082TAtanIndex]
theorem q11EdgeS000G032082TAtanRatio_exact : (q11EdgeS000G032082TAtanReduced - (q11EdgeS000G032082TAtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082TAtanReduced * ((q11EdgeS000G032082TAtanIndex : Rat) / 4)) = q11EdgeS000G032082TAtanRatio := by
  have hBridge1 : q11EdgeS000G032082TAtanReduced = N3.frac (48696) (1953125) := rfl
  have hBridge2 : q11EdgeS000G032082TAtanRatio = N3.frac (48696) (1953125) := rfl
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge5 : (q11EdgeS000G032082TAtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS000G032082TAtanIndex : Rat) = N3.frac (0) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge13 : ((q11EdgeS000G032082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : ((48696 : Int) * 1 - (0 : Int) * 1953125) * (1953125 : Int) = (48696 : Int) * 1953125 * 1 := rfl
  have hBridge18 : (q11EdgeS000G032082TAtanReduced - ((q11EdgeS000G032082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (48696) (1953125) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (48696 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1953125 * 1 := rfl
  have hBridge23 : (q11EdgeS000G032082TAtanReduced * ((q11EdgeS000G032082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge28 : ((1 : Rat) + (q11EdgeS000G032082TAtanReduced * ((q11EdgeS000G032082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (48696 : Int) * 1 * (1953125 : Int) = (48696 : Int) * 1953125 * (1 : Int) := rfl
  have hBridge34 : ((q11EdgeS000G032082TAtanReduced - ((q11EdgeS000G032082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082TAtanReduced * ((q11EdgeS000G032082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (48696) (1953125) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (48696 : Int) * 1953125 = (48696 : Int) * 1953125 := rfl
  have hBridge38 : ((q11EdgeS000G032082TAtanReduced - ((q11EdgeS000G032082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082TAtanReduced * ((q11EdgeS000G032082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082TAtanDown_exact : rdn q11EdgeS000G032082TAtanRatio = q11EdgeS000G032082TAtanDown := by
  have hBridge1 : q11EdgeS000G032082TAtanRatio = N3.frac (48696) (1953125) := rfl
  have hInt2 : 0 < (1953125 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (27413410931 : Int) * 1953125 ≤ (48696 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1570721 rfl
  have hInt4 : (48696 : Int) * 1099511627776 < ((27413410931 : Int)+1) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382403 rfl
  have hBridge5 : ⌊q11EdgeS000G032082TAtanRatio * (1099511627776 : Rat)⌋ = (27413410931 : Int) := N3.floor_mul (27413410931 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS000G032082TAtanRatio) = N3.frac (27413410931) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27413410931 : Int) * 1099511627776 = (27413410931 : Int) * 1099511627776 := rfl
  have hBridge11 : (rdn q11EdgeS000G032082TAtanRatio) = q11EdgeS000G032082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS000G032082TAtanUp_exact : rup q11EdgeS000G032082TAtanRatio = q11EdgeS000G032082TAtanUp := by
  have hBridge1 : q11EdgeS000G032082TAtanRatio = N3.frac (48696) (1953125) := rfl
  have hBridge2 : (-q11EdgeS000G032082TAtanRatio) = N3.frac (-48696) (1953125) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (48696) (1953125))
  have hInt3 : 0 < (1953125 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt4 : (-27413410932 : Int) * 1953125 ≤ (-48696 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 382404 rfl
  have hInt5 : (-48696 : Int) * 1099511627776 < ((-27413410932 : Int)+1) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570720 rfl
  have hBridge6 : ⌊(-q11EdgeS000G032082TAtanRatio) * (1099511627776 : Rat)⌋ = (-27413410932 : Int) := N3.floor_mul (-27413410932 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS000G032082TAtanRatio) = N3.frac (27413410932) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS000G032082TAtanUp = N3.frac (6853352733) (274877906944) := rfl
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27413410932 : Int) * 274877906944 = (6853352733 : Int) * 1099511627776 := rfl
  have hBridge12 : (rup q11EdgeS000G032082TAtanRatio) = q11EdgeS000G032082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS000G032082TAtanH0 : Rat := ((8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G032082TAtanH1 : Rat := ((2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G032082TAtanH2 : Rat := ((1223881614508445390675461281624848834939448759063072971104648513563746348893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G032082TAtanH3 : Rat := ((144618743033904873445749695152366921906912843968175 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G032082TAtanH4 : Rat := ((13291420559871074089187087 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G032082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082TAtanP1 : Rat := ((751495098871870286761 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G032082TAtanP2 : Rat := ((564744883628442097945649392092708371871121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G032082TAtanP3 : Rat := ((424403012159738973618928774695908087480943493345277692404529081 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G032082TAtanP4 : Rat := ((318936783584502607548120083063164613132239948469281084956539794231858059466633796641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G032082TAtanP5 : Rat := ((239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G032082TAtanP6 : Rat := ((180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G032082TAtanH6_exact : hsum (-q11EdgeS000G032082TAtanDown ^ 2) 6 0 = q11EdgeS000G032082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS000G032082TAtanH6 = N3.frac (0) (1) := rfl
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge6 : (0 : Rat) = q11EdgeS000G032082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS000G032082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS000G032082TAtanH5_exact : hsum (-q11EdgeS000G032082TAtanDown ^ 2) 5 1 = q11EdgeS000G032082TAtanH5 := by
  have hBridge1 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (-751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082TAtanH6 = N3.frac (0) (1) := rfl
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (-751495098871870286761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082TAtanH5 = N3.frac (1) (11) := rfl
  have hInt23 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH6)) = q11EdgeS000G032082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS000G032082TAtanDown ^ 2) 5 0 q11EdgeS000G032082TAtanH6 q11EdgeS000G032082TAtanH5
    q11EdgeS000G032082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5d2b0ba770b0d04e : q11EdgeS000G032082TAtanH4 = N3.frac (13291420559871074089187087) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanH4_exact : hsum (-q11EdgeS000G032082TAtanDown ^ 2) 4 2 = q11EdgeS000G032082TAtanH4 := by
  have hBridge1 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (-751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082TAtanH5 = N3.frac (1) (11) := rfl
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-751495098871870286761 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-751495098871870286761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH5) = N3.frac (-751495098871870286761) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-751495098871870286761 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291420559871074089187087 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH5)) = N3.frac (13291420559871074089187087) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082TAtanH4 = N3.frac (13291420559871074089187087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d2b0ba770b0d04e
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13291420559871074089187087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291420559871074089187087 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH5)) = q11EdgeS000G032082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS000G032082TAtanDown ^ 2) 4 1 q11EdgeS000G032082TAtanH5 q11EdgeS000G032082TAtanH4
    q11EdgeS000G032082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_9753e47e13d5c679 : q11EdgeS000G032082TAtanH3 = N3.frac (144618743033904873445749695152366921906912843968175) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanH3_exact : hsum (-q11EdgeS000G032082TAtanDown ^ 2) 3 3 = q11EdgeS000G032082TAtanH3 := by
  have hBridge1 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (-751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082TAtanH4 = N3.frac (13291420559871074089187087) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d2b0ba770b0d04e
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-751495098871870286761 : Int) * (13291420559871074089187087 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9988437407787922345014755220728148432068255207 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH4) = N3.frac (-9988437407787922345014755220728148432068255207) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9988437407787922345014755220728148432068255207 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144618743033904873445749695152366921906912843968175 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH4)) = N3.frac (144618743033904873445749695152366921906912843968175) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082TAtanH3 = N3.frac (144618743033904873445749695152366921906912843968175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9753e47e13d5c679
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (144618743033904873445749695152366921906912843968175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144618743033904873445749695152366921906912843968175 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH4)) = q11EdgeS000G032082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS000G032082TAtanDown ^ 2) 3 2 q11EdgeS000G032082TAtanH4 q11EdgeS000G032082TAtanH3
    q11EdgeS000G032082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_2fd496332cba6966 : q11EdgeS000G032082TAtanH2 = N3.frac (1223881614508445390675461281624848834939448759063072971104648513563746348893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanH2_exact : hsum (-q11EdgeS000G032082TAtanDown ^ 2) 2 4 = q11EdgeS000G032082TAtanH2 := by
  have hBridge1 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (-751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082TAtanH3 = N3.frac (144618743033904873445749695152366921906912843968175) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9753e47e13d5c679
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-751495098871870286761 : Int) * (144618743033904873445749695152366921906912843968175 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-108680276594989945152777277998739305799516294346193374724916786407831175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH3) = N3.frac (-108680276594989945152777277998739305799516294346193374724916786407831175) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-108680276594989945152777277998739305799516294346193374724916786407831175 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223881614508445390675461281624848834939448759063072971104648513563746348893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH3)) = N3.frac (1223881614508445390675461281624848834939448759063072971104648513563746348893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082TAtanH2 = N3.frac (1223881614508445390675461281624848834939448759063072971104648513563746348893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fd496332cba6966
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1223881614508445390675461281624848834939448759063072971104648513563746348893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223881614508445390675461281624848834939448759063072971104648513563746348893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH3)) = q11EdgeS000G032082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS000G032082TAtanDown ^ 2) 2 3 q11EdgeS000G032082TAtanH3 q11EdgeS000G032082TAtanH2
    q11EdgeS000G032082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_0ba7a47445bdf1f4 : q11EdgeS000G032082TAtanH1 = N3.frac (2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanH1_exact : hsum (-q11EdgeS000G032082TAtanDown ^ 2) 1 5 = q11EdgeS000G032082TAtanH1 := by
  have hBridge1 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (-751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082TAtanH2 = N3.frac (1223881614508445390675461281624848834939448759063072971104648513563746348893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2fd496332cba6966
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-751495098871870286761 : Int) * (1223881614508445390675461281624848834939448759063072971104648513563746348893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-919741034902488404896298002854394477544216403000016356237026031959020058169423153776806664905573 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH2) = N3.frac (-919741034902488404896298002854394477544216403000016356237026031959020058169423153776806664905573) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-919741034902488404896298002854394477544216403000016356237026031959020058169423153776806664905573 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH2)) = N3.frac (2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082TAtanH1 = N3.frac (2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ba7a47445bdf1f4
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH2)) = q11EdgeS000G032082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS000G032082TAtanDown ^ 2) 1 4 q11EdgeS000G032082TAtanH2 q11EdgeS000G032082TAtanH1
    q11EdgeS000G032082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_578f99e8f52d5811 : q11EdgeS000G032082TAtanH0 = N3.frac (8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanH0_exact : hsum (-q11EdgeS000G032082TAtanDown ^ 2) 0 6 = q11EdgeS000G032082TAtanH0 := by
  have hBridge1 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (-751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082TAtanH1 = N3.frac (2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0ba7a47445bdf1f4
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-751495098871870286761 : Int) * (2466145285453748656761353772622978297888579506918933932932596031002704763218470412122744403746839707 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1853296095124461618503089959342914868303016529350831429509065593399144697534429866042190597231933886827321384189591219027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH1) = N3.frac (-1853296095124461618503089959342914868303016529350831429509065593399144697534429866042190597231933886827321384189591219027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1853296095124461618503089959342914868303016529350831429509065593399144697534429866042190597231933886827321384189591219027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH1)) = N3.frac (8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082TAtanH0 = N3.frac (8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_578f99e8f52d5811
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS000G032082TAtanDown ^ 2)) * q11EdgeS000G032082TAtanH1)) = q11EdgeS000G032082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS000G032082TAtanDown ^ 2) 0 5 q11EdgeS000G032082TAtanH1 q11EdgeS000G032082TAtanH0
    q11EdgeS000G032082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS000G032082TAtanP0_exact : (q11EdgeS000G032082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS000G032082TAtanP0 = N3.frac (1) (1) := rfl
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_8f7862d9580871f4 : q11EdgeS000G032082TAtanP1 = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanP1_exact : (q11EdgeS000G032082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082TAtanP1 := by
  have hBridge1 : q11EdgeS000G032082TAtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge9 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (751495098871870286761 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS000G032082TAtanP0 * (q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS000G032082TAtanP1 = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f7862d9580871f4
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (751495098871870286761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (751495098871870286761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082TAtanP0 * (q11EdgeS000G032082TAtanDown ^ 2)) = q11EdgeS000G032082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082TAtanDown ^ 2) 0 q11EdgeS000G032082TAtanP0 q11EdgeS000G032082TAtanP1 q11EdgeS000G032082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_884b8897fa0e1194 : q11EdgeS000G032082TAtanP2 = N3.frac (564744883628442097945649392092708371871121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanP2_exact : (q11EdgeS000G032082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082TAtanP2 := by
  have hBridge1 : q11EdgeS000G032082TAtanP1 = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8f7862d9580871f4
  have hBridge2 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge9 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (751495098871870286761 : Int) * (751495098871870286761 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (564744883628442097945649392092708371871121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS000G032082TAtanP1 * (q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (564744883628442097945649392092708371871121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS000G032082TAtanP2 = N3.frac (564744883628442097945649392092708371871121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_884b8897fa0e1194
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564744883628442097945649392092708371871121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (564744883628442097945649392092708371871121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082TAtanP1 * (q11EdgeS000G032082TAtanDown ^ 2)) = q11EdgeS000G032082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082TAtanDown ^ 2) 1 q11EdgeS000G032082TAtanP1 q11EdgeS000G032082TAtanP2 q11EdgeS000G032082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_ddf3fa19f9a9a477 : q11EdgeS000G032082TAtanP3 = N3.frac (424403012159738973618928774695908087480943493345277692404529081) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanP3_exact : (q11EdgeS000G032082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082TAtanP3 := by
  have hBridge1 : q11EdgeS000G032082TAtanP2 = N3.frac (564744883628442097945649392092708371871121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_884b8897fa0e1194
  have hBridge2 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge9 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (564744883628442097945649392092708371871121 : Int) * (751495098871870286761 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (424403012159738973618928774695908087480943493345277692404529081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS000G032082TAtanP2 * (q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (424403012159738973618928774695908087480943493345277692404529081) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS000G032082TAtanP3 = N3.frac (424403012159738973618928774695908087480943493345277692404529081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddf3fa19f9a9a477
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424403012159738973618928774695908087480943493345277692404529081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (424403012159738973618928774695908087480943493345277692404529081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082TAtanP2 * (q11EdgeS000G032082TAtanDown ^ 2)) = q11EdgeS000G032082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082TAtanDown ^ 2) 2 q11EdgeS000G032082TAtanP2 q11EdgeS000G032082TAtanP3 q11EdgeS000G032082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d18181df065f334 : q11EdgeS000G032082TAtanP4 = N3.frac (318936783584502607548120083063164613132239948469281084956539794231858059466633796641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanP4_exact : (q11EdgeS000G032082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082TAtanP4 := by
  have hBridge1 : q11EdgeS000G032082TAtanP3 = N3.frac (424403012159738973618928774695908087480943493345277692404529081) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ddf3fa19f9a9a477
  have hBridge2 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge9 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (424403012159738973618928774695908087480943493345277692404529081 : Int) * (751495098871870286761 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (318936783584502607548120083063164613132239948469281084956539794231858059466633796641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS000G032082TAtanP3 * (q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (318936783584502607548120083063164613132239948469281084956539794231858059466633796641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS000G032082TAtanP4 = N3.frac (318936783584502607548120083063164613132239948469281084956539794231858059466633796641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d18181df065f334
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318936783584502607548120083063164613132239948469281084956539794231858059466633796641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (318936783584502607548120083063164613132239948469281084956539794231858059466633796641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082TAtanP3 * (q11EdgeS000G032082TAtanDown ^ 2)) = q11EdgeS000G032082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082TAtanDown ^ 2) 3 q11EdgeS000G032082TAtanP3 q11EdgeS000G032082TAtanP4 q11EdgeS000G032082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_d28097a9ea84a10b : q11EdgeS000G032082TAtanP5 = N3.frac (239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanP5_exact : (q11EdgeS000G032082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082TAtanP5 := by
  have hBridge1 : q11EdgeS000G032082TAtanP4 = N3.frac (318936783584502607548120083063164613132239948469281084956539794231858059466633796641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d18181df065f334
  have hBridge2 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge9 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (318936783584502607548120083063164613132239948469281084956539794231858059466633796641 : Int) * (751495098871870286761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS000G032082TAtanP4 * (q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS000G032082TAtanP5 = N3.frac (239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d28097a9ea84a10b
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082TAtanP4 * (q11EdgeS000G032082TAtanDown ^ 2)) = q11EdgeS000G032082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082TAtanDown ^ 2) 4 q11EdgeS000G032082TAtanP4 q11EdgeS000G032082TAtanP5 q11EdgeS000G032082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc3bf3c9c1b8898f : q11EdgeS000G032082TAtanP6 = N3.frac (180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanP6_exact : (q11EdgeS000G032082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082TAtanP6 := by
  have hBridge1 : q11EdgeS000G032082TAtanP5 = N3.frac (239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d28097a9ea84a10b
  have hBridge2 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (27413410931 : Int) * (27413410931 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (751495098871870286761 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS000G032082TAtanDown ^ 2) = (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanDown) := pow_two q11EdgeS000G032082TAtanDown
  have hBridge9 : (q11EdgeS000G032082TAtanDown ^ 2) = N3.frac (751495098871870286761) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (239679429713712083303081327455852731062689217562191009215133160947741560740205812765863364806762828569801 : Int) * (751495098871870286761 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS000G032082TAtanP5 * (q11EdgeS000G032082TAtanDown ^ 2)) = N3.frac (180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS000G032082TAtanP6 = N3.frac (180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bc3bf3c9c1b8898f
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082TAtanP5 * (q11EdgeS000G032082TAtanDown ^ 2)) = q11EdgeS000G032082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082TAtanDown ^ 2) 5 q11EdgeS000G032082TAtanP5 q11EdgeS000G032082TAtanP6 q11EdgeS000G032082TAtanP5_exact hBridge19
def q11EdgeS000G032082TAtanSeries : QI := ⟨((3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Rat) / (45045 * 2 ^ 520)), ((3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G032082TAtanShifted : QI := ⟨((3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Rat) / (45045 * 2 ^ 520)), ((3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G032082TAtanPositive : QI := ⟨((3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Rat) / (45045 * 2 ^ 520)), ((3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G032082TAtanValue : QI := ⟨((27407732787 : Rat) / 1099511627776), ((27407732789 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f03c4378497fc9e2 : q11EdgeS000G032082TAtanSeries.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_77e6f6f06b608ca6 : q11EdgeS000G032082TAtanSeries.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS000G032082TAtanSeries_exact : atser q11EdgeS000G032082TAtanRatio = q11EdgeS000G032082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS000G032082TAtanRatio q11EdgeS000G032082TAtanDown q11EdgeS000G032082TAtanUp q11EdgeS000G032082TAtanH0 q11EdgeS000G032082TAtanP6 q11EdgeS000G032082TAtanSeries
    q11EdgeS000G032082TAtanDown_exact q11EdgeS000G032082TAtanUp_exact q11EdgeS000G032082TAtanH0_exact q11EdgeS000G032082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS000G032082TAtanSeries.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f03c4378497fc9e2
      have hBridge3 : q11EdgeS000G032082TAtanSeries.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77e6f6f06b608ca6
      have hBridge4 : q11EdgeS000G032082TAtanDown = N3.frac (27413410931) (1099511627776) := rfl
      have hBridge5 : q11EdgeS000G032082TAtanUp = N3.frac (6853352733) (274877906944) := rfl
      have hBridge6 : q11EdgeS000G032082TAtanH0 = N3.frac (8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_578f99e8f52d5811
      have hBridge7 : q11EdgeS000G032082TAtanP6 = N3.frac (180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bc3bf3c9c1b8898f
      have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
      have hInt10 : (0 : Int) * 1099511627776 ≤ (27413410931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27413410931 rfl
      have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (27413410931 : Int) * (8945642531476013801539256841031093229684127555623908640528725604819944865590820309525678958518445652038577169501380473328813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (245230574757183068311423128111538300453502956010538767651215516114670662865204719246408050986646253602723753812096183287142036251454903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanH0) = N3.frac (245230574757183068311423128111538300453502956010538767651215516114670662865204719246408050986646253602723753812096183287142036251454903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := rfl
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (27413410931 : Int) * (180117916730259547100840364081654375847362140894853913948615590425326959643441720902533081788400349344636465032765881374704561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4937646467362244846961286596002043843418059700722550406287111998882677014738521134250951569887251165728475956750423485641175319412956291 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanP6) = N3.frac (4937646467362244846961286596002043843418059700722550406287111998882677014738521134250951569887251165728475956750423485641175319412956291) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt30 : (4937646467362244846961286596002043843418059700722550406287111998882677014738521134250951569887251165728475956750423485641175319412956291 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4937646467362244846961286596002043843418059700722550406287111998882677014738521134250951569887251165728475956750423485641175319412956291 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (4937646467362244846961286596002043843418059700722550406287111998882677014738521134250951569887251165728475956750423485641175319412956291) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((245230574757183068311423128111538300453502956010538767651215516114670662865204719246408050986646253602723753812096183287142036251454903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4937646467362244846961286596002043843418059700722550406287111998882677014738521134250951569887251165728475956750423485641175319412956291 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanH0) - ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((245230574757183068311423128111538300453502956010538767651215516114670662865204719246408050986646253602723753812096183287142036251454903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4937646467362244846961286596002043843418059700722550406287111998882677014738521134250951569887251165728475956750423485641175319412956291 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3854052456577623725988743064346526972094290137863769497564189950762526302567771699091974341230661396954096646436787968240865060556585864120251686455383908100379 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanH0) + ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (3854052456577623725988743064346526972094290137863769497564189950762526302567771699091974341230661396954096646436787968240865060556585864120251686455383908100379) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt43 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt45 : ((6853352733 : Int) * 1099511627776 - (27413410931 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
      have hBridge46 : (q11EdgeS000G032082TAtanUp - q11EdgeS000G032082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt49 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((3854052456577623725988743064346526972094290137863769497564189950762526302567771699091974341230661396954096646436787968240865060556585864120251686455383908100379 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanH0) + ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS000G032082TAtanUp - q11EdgeS000G032082TAtanDown)) = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanH0) - ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS000G032082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanH0) + ((q11EdgeS000G032082TAtanDown * q11EdgeS000G032082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS000G032082TAtanUp - q11EdgeS000G032082TAtanDown)) = q11EdgeS000G032082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_c43a449ecd6e5408 : q11EdgeS000G032082TAtanShifted.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_cb5a76ead8829f56 : q11EdgeS000G032082TAtanShifted.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS000G032082TAtanShifted_exact : atanS q11EdgeS000G032082TAtanReduced = q11EdgeS000G032082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS000G032082TAtanReduced q11EdgeS000G032082TAtanRatio q11EdgeS000G032082TAtanIndex q11EdgeS000G032082TAtanSeries q11EdgeS000G032082TAtanShifted
    q11EdgeS000G032082TAtanIndex_exact q11EdgeS000G032082TAtanRatio_exact q11EdgeS000G032082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS000G032082TAtanShifted.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c43a449ecd6e5408
      have hBridge3 : q11EdgeS000G032082TAtanShifted.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb5a76ead8829f56
      have hBridge4 : q11EdgeS000G032082TAtanSeries.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f03c4378497fc9e2
      have hBridge5 : q11EdgeS000G032082TAtanSeries.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77e6f6f06b608ca6
      have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge10 : ((0 : Rat) + q11EdgeS000G032082TAtanSeries.lo) = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
      have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge15 : ((0 : Rat) + q11EdgeS000G032082TAtanSeries.hi) = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt18 : (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge19 : ((0 : Rat) + q11EdgeS000G032082TAtanSeries.lo) = q11EdgeS000G032082TAtanShifted.lo := by simpa only [hBridge10, hBridge2] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt21 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt22 : (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge23 : ((0 : Rat) + q11EdgeS000G032082TAtanSeries.hi) = q11EdgeS000G032082TAtanShifted.hi := by simpa only [hBridge15, hBridge3] using N3.eq hInt20 hInt21 hInt22
      simp only [q11QIFields082, q11EdgeS000G032082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge19, hBridge23⟩)
private theorem root158SharedFracBridge_af409f95558bb781 : q11EdgeS000G032082TAtanPositive.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_788ff2609070aeae : q11EdgeS000G032082TAtanPositive.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082TAtanPositive_exact : atanP q11EdgeS000G032082TAtanMagnitude = q11EdgeS000G032082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082TAtanMagnitude q11EdgeS000G032082TAtanReduced q11EdgeS000G032082TAtanShifted q11EdgeS000G032082TAtanPositive q11EdgeS000G032082TAtanReduced_exact q11EdgeS000G032082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS000G032082TAtanMagnitude = N3.frac (48696) (1953125) := rfl
  have hBridge2 : q11EdgeS000G032082TAtanShifted.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c43a449ecd6e5408
  have hBridge3 : q11EdgeS000G032082TAtanShifted.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb5a76ead8829f56
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (48696 : Int) * 1 ≤ (1 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1904429 rfl
  have hBridge8 : q11EdgeS000G032082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082TAtanPositive.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af409f95558bb781
  have hBridge10 : q11EdgeS000G032082TAtanPositive.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_788ff2609070aeae
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS000G032082TAtanShifted.lo = q11EdgeS000G032082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS000G032082TAtanShifted.hi = q11EdgeS000G032082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS000G032082TAtanValue_exact : atanI q11LiteralS000G032082T = q11EdgeS000G032082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS000G032082T q11EdgeS000G032082TAtanMagnitude q11EdgeS000G032082TAtanPositive q11EdgeS000G032082TAtanValue q11EdgeS000G032082TAtanMagnitude_exact q11EdgeS000G032082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS000G032082T = N3.frac (48696) (1953125) := rfl
  have hBridge2 : q11EdgeS000G032082TAtanPositive.lo = N3.frac (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af409f95558bb781
  have hBridge3 : q11EdgeS000G032082TAtanPositive.hi = N3.frac (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_788ff2609070aeae
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt7 : (0 : Int) * 1953125 ≤ (48696 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48696 rfl
  have hBridge8 : (0 : Rat) ≤ q11LiteralS000G032082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt10 : (27407732787 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40018384422848113048565655384253316050072900059409601056620857045059524566421218459099013610295140295757853333849738752901500554513643013995232976303953421533184 rfl
  have hInt11 : (3854052456577623725954525174327706615304848421753475333729302797036519028252202012939717389518523445493737552057469317662366722176305429364758341491852121003749 : Int) * 1099511627776 < ((27407732787 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 114594020877443544257114205363057362685877956488067995026465946214446871781652489974831335896502469918718302839464888872239579420209975096273465575882685453172735 rfl
  have hBridge12 : (rdn q11EdgeS000G032082TAtanPositive.lo) = N3.frac (27407732787) 1099511627776 := root129_rdn_cert (27407732787 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((27407732789 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40018384460471081002218969153137470620781319287699205947174658732988506488450705612323642797540644494247715221210210851114896671891095292783159564837877725528063 rfl
  have hInt15 : (3854052456718242889437726934409111019310323314106215100900533576252977027814096569067110683588980585366591642277682372353228821884911318184725227267005749078299 : Int) * 1099511627776 ≤ (27407732789 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 114594020839820576303460891594173208115169537259778390135912144526517889859623002821606706709256965720228440952104416774026183302832522817485538987348761149177856 rfl
  have hBridge16 : (rup q11EdgeS000G032082TAtanPositive.hi) = N3.frac (27407732789) 1099511627776 := root129_rup_cert (27407732789 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS000G032082TAtanValue.lo = N3.frac (27407732787) (1099511627776) := rfl
  have hBridge18 : q11EdgeS000G032082TAtanValue.hi = N3.frac (27407732789) (1099511627776) := rfl
  have hInt19 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27407732787 : Int) * 1099511627776 = (27407732787 : Int) * 1099511627776 := rfl
  have hBridge22 : (rdn q11EdgeS000G032082TAtanPositive.lo) = q11EdgeS000G032082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27407732789 : Int) * 1099511627776 = (27407732789 : Int) * 1099511627776 := rfl
  have hBridge26 : (rup q11EdgeS000G032082TAtanPositive.hi) = q11EdgeS000G032082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS000G032082T : QI := ⟨((27407732787 : Rat) / 549755813888), ((27407732789 : Rat) / 549755813888)⟩
theorem q11EdgeS000G032082T_exact : smul 2 (atanI q11LiteralS000G032082T) = q11EdgeS000G032082T := by
  exact q11TFromAtan082_exact q11LiteralS000G032082T q11EdgeS000G032082TAtanValue q11EdgeS000G032082T q11EdgeS000G032082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS000G032082TAtanValue.lo = N3.frac (27407732787) (1099511627776) := rfl
      have hBridge8 : q11EdgeS000G032082TAtanValue.hi = N3.frac (27407732789) (1099511627776) := rfl
      have hBridge9 : q11EdgeS000G032082T.lo = N3.frac (27407732787) (549755813888) := rfl
      have hBridge10 : q11EdgeS000G032082T.hi = N3.frac (27407732789) (549755813888) := rfl
      have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt14 : (2 : Int) * (27407732787 : Int) * (549755813888 : Int) = (27407732787 : Int) * 1 * 1099511627776 := rfl
      have hBridge15 : ((2 : Rat) * q11EdgeS000G032082TAtanValue.lo) = N3.frac (27407732787) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt18 : (27407732787 : Int) * 549755813888 = (27407732787 : Int) * 549755813888 := rfl
      have hBridge19 : ((2 : Rat) * q11EdgeS000G032082TAtanValue.lo) = q11EdgeS000G032082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt23 : (2 : Int) * (27407732789 : Int) * (549755813888 : Int) = (27407732789 : Int) * 1 * 1099511627776 := rfl
      have hBridge24 : ((2 : Rat) * q11EdgeS000G032082TAtanValue.hi) = N3.frac (27407732789) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt27 : (27407732789 : Int) * 549755813888 = (27407732789 : Int) * 549755813888 := rfl
      have hBridge28 : ((2 : Rat) * q11EdgeS000G032082TAtanValue.hi) = q11EdgeS000G032082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
