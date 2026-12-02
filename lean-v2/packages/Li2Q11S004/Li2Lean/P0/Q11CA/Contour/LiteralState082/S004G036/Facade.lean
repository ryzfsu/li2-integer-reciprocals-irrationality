/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.Edges08_08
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

def q11EdgeS004G036082PE : List EV := [q11EdgeS004G036082P00, q11EdgeS004G036082P01, q11EdgeS004G036082P02, q11EdgeS004G036082P03, q11EdgeS004G036082P04, q11EdgeS004G036082P05, q11EdgeS004G036082P06, q11EdgeS004G036082P07, q11EdgeS004G036082P08]
def q11EdgeS004G036082FE : List EV := [q11EdgeS004G036082F00, q11EdgeS004G036082F01, q11EdgeS004G036082F02, q11EdgeS004G036082F03, q11EdgeS004G036082F04]
theorem q11EdgeS004G036082PE_exact : q11PEdges q11EdgeS004G036082X q11EdgeS004G036082Y = q11EdgeS004G036082PE := by
  change [edge (q11EdgeS004G036082X - pinnedEdge 0) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X - pinnedEdge 1) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X - pinnedEdge 2) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X - pinnedEdge 3) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X - pinnedEdge 4) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X - pinnedEdge 5) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X - pinnedEdge 6) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X - pinnedEdge 7) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X - pinnedEdge 8) q11EdgeS004G036082Y] = q11EdgeS004G036082PE
  rw [q11EdgeS004G036082P00_exact, q11EdgeS004G036082P01_exact, q11EdgeS004G036082P02_exact, q11EdgeS004G036082P03_exact, q11EdgeS004G036082P04_exact, q11EdgeS004G036082P05_exact, q11EdgeS004G036082P06_exact, q11EdgeS004G036082P07_exact, q11EdgeS004G036082P08_exact]
  rfl
theorem q11EdgeS004G036082FE_exact : q11FEdges q11EdgeS004G036082X q11EdgeS004G036082Y = q11EdgeS004G036082FE := by
  change [edge (q11EdgeS004G036082X + frequencyEdge 0) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X + frequencyEdge 1) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X + frequencyEdge 2) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X + frequencyEdge 3) q11EdgeS004G036082Y, edge (q11EdgeS004G036082X + frequencyEdge 4) q11EdgeS004G036082Y] = q11EdgeS004G036082FE
  rw [q11EdgeS004G036082F00_exact, q11EdgeS004G036082F01_exact, q11EdgeS004G036082F02_exact, q11EdgeS004G036082F03_exact, q11EdgeS004G036082F04_exact]
  rfl
def q11EdgeS004G036082W : QI := ⟨((-1310526179531293055099511418880719206274415159 : Rat) / 219097239710660034560000000000000000000000000), ((-62905256572117655655462517782084378416031167033 : Rat) / 10516667506111681658880000000000000000000000000)⟩
def q11EdgeS004G036082D : QI := ⟨((30912355977651779236022340337524552424787 : Rat) / 14358756701677816024924160000000000000000), ((30912356057759459493595195199978019141523 : Rat) / 14358756701677816024924160000000000000000)⟩
theorem q11EdgeS004G036082WCore_exact : q11WIcore q11EdgeS004G036082X q11EdgeS004G036082PE q11EdgeS004G036082FE q11EdgeS004G036082E0 q11EdgeS004G036082E2 q11LiteralS004G036082FS48 = q11EdgeS004G036082W := by
  exact q11WICore082_exact q11EdgeS004G036082X q11EdgeS004G036082PE q11EdgeS004G036082FE q11EdgeS004G036082E0 q11EdgeS004G036082E2 q11LiteralS004G036082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS004G036082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS004G036082X = (Li2Lean.P0.Q11Data.N3.frac (5605035939744992) (3264803286055625)) := by unfold q11EdgeS004G036082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS004G036082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (399466589831) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (199733294919) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS004G036082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (323864493143) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (323864493465) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS004G036082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (256394759941) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (256394759947) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS004G036082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (197236107247) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (49309026813) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS004G036082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (36624777197) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (18312388599) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS004G036082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (104191020087) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (104191020091) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS004G036082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (35084899471) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (70169798949) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS004G036082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11021921571) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (22043843309) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS004G036082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6332153243) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1583038311) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS004G036082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (505201580275) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1010403160631) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS004G036082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1088606069871) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2177212140401) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS004G036082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3657701168553) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (228606323035) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS004G036082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5386341194443) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5386341194451) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS004G036082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (457441889641) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (7319070234269) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS004G036082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (574159543155) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (71769942895) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS004G036082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8987617971) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-561726123) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS004G036082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (42105348889) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (42105348967) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS004G036082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0035 : ((399466589831 : Int) * (68719476736) - (1583038311) * (1099511627776)) * (1099511627776) = (374137976855) * (1099511627776) * (68719476736) := rfl
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (399466589831) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1583038311) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (374137976855) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0038 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0039 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0040 : ((199733294919 : Int) * (274877906944) - (6332153243) * (549755813888)) * (549755813888) = (187068988433) * (549755813888) * (274877906944) := rfl
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (199733294919) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (6332153243) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (187068988433) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (374137976855) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (187068988433) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0044 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0046 : ((574159543155 : Int) * (68719476736) - (-561726123) * (1099511627776)) * (1099511627776) = (583147161123) * (1099511627776) * (68719476736) := rfl
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (574159543155) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-561726123) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (583147161123) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0051 : ((71769942895 : Int) * (1099511627776) - (-8987617971) * (137438953472)) * (1099511627776) = (583147161131) * (137438953472) * (1099511627776) := rfl
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (71769942895) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-8987617971) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (583147161131) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082E0.g q11EdgeS004G036082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (583147161123) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (583147161131) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0056 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0057 : ((374137976855 : Int) * (1099511627776) + (583147161123) * (1099511627776)) * (549755813888) = (478642568989) * (1099511627776) * (1099511627776) := rfl
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (374137976855) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (583147161123) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (478642568989) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0062 : ((187068988433 : Int) * (1099511627776) + (583147161131) * (549755813888)) * (1099511627776) = (957285137997) * (549755813888) * (1099511627776) := rfl
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (187068988433) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (583147161131) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (957285137997) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082E0.g q11EdgeS004G036082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (478642568989) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (957285137997) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0067 : (53490537038735360000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0068 : ((5605035939744992 : Int) * (1257187716482548928405104471)) * (53490537038735360000000000000000000000000) = (220205697934082006291072362571092464345601) * (3264803286055625) * (524288000000000000000000000) := rfl
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (5605035939744992) (3264803286055625)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (220205697934082006291072362571092464345601) (53490537038735360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (3264803286055625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0072 : (6686317129841920000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0073 : ((5605035939744992 : Int) * (157148464642155793327314923)) * (6686317129841920000000000000000000000000) = (27525712256094635781479545705266271753613) * (3264803286055625) * (65536000000000000000000000) := rfl
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (5605035939744992) (3264803286055625)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (27525712256094635781479545705266271753613) (6686317129841920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0076 : (0 : Int) < (3264803286055625) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3264803286055624 rfl
      have hN3W0077 : (0 : Int) * (3264803286055625) ≤ (5605035939744992) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5605035939744992 rfl
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5605035939744992) (3264803286055625)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (220205697934082006291072362571092464345601) (53490537038735360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (27525712256094635781479545705266271753613) (6686317129841920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0109 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0110 : ((505201580275 : Int) * (137438953472) - (71769942895) * (549755813888)) * (549755813888) = (218121808695) * (549755813888) * (137438953472) := rfl
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (505201580275) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (71769942895) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (218121808695) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0114 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0115 : ((1010403160631 : Int) * (1099511627776) - (574159543155) * (1099511627776)) * (274877906944) = (109060904369) * (1099511627776) * (1099511627776) := rfl
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (1010403160631) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (574159543155) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (109060904369) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (218121808695) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (109060904369) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (53490537038735360000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0119 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0120 : (855848592619765760000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0121 : ((220205697934082006291072362571092464345601 : Int) * (549755813888) + (218121808695) * (53490537038735360000000000000000000000000)) * (855848592619765760000000000000000000000000) = (3862858731808437137554177843080075865076491) * (53490537038735360000000000000000000000000) * (549755813888) := rfl
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (220205697934082006291072362571092464345601) (53490537038735360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (218121808695) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (3862858731808437137554177843080075865076491) (855848592619765760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (6686317129841920000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0125 : (427924296309882880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0126 : ((27525712256094635781479545705266271753613 : Int) * (274877906944) + (109060904369) * (6686317129841920000000000000000000000000)) * (427924296309882880000000000000000000000000) = (1931429366855089968165023197189806284809357) * (6686317129841920000000000000000000000000) * (274877906944) := rfl
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (27525712256094635781479545705266271753613) (6686317129841920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (109060904369) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1931429366855089968165023197189806284809357) (427924296309882880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3862858731808437137554177843080075865076491) (855848592619765760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1931429366855089968165023197189806284809357) (427924296309882880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (855848592619765760000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0131 : (855848592619765760000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0132 : ((3862858731808437137554177843080075865076491 : Int) * (2000000000000000000000) + (1693147180559945309417) * (855848592619765760000000000000000000000000)) * (855848592619765760000000000000000000000000) = (4587397547598613944460745603636706946036491) * (855848592619765760000000000000000000000000) * (2000000000000000000000) := rfl
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (3862858731808437137554177843080075865076491) (855848592619765760000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4587397547598613944460745603636706946036491) (855848592619765760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (427924296309882880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0136 : (427924296309882880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0137 : ((1931429366855089968165023197189806284809357 : Int) * (1000000000000000000000) + (846573590279972654709) * (427924296309882880000000000000000000000000)) * (427924296309882880000000000000000000000000) = (2293698774750178371618521039616276766729357) * (427924296309882880000000000000000000000000) * (1000000000000000000000) := rfl
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (1931429366855089968165023197189806284809357) (427924296309882880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2293698774750178371618521039616276766729357) (427924296309882880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4587397547598613944460745603636706946036491) (855848592619765760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2293698774750178371618521039616276766729357) (427924296309882880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0168 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0169 : ((399466589831 : Int) * (1099511627776) - (323864493465) * (1099511627776)) * (549755813888) = (37801048183) * (1099511627776) * (1099511627776) := rfl
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (399466589831) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (323864493465) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (37801048183) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0174 : ((199733294919 : Int) * (1099511627776) - (323864493143) * (549755813888)) * (1099511627776) = (75602096695) * (549755813888) * (1099511627776) := rfl
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (199733294919) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (323864493143) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (75602096695) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37801048183) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (75602096695) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0178 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0179 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0180 : ((7 : Int) * (37801048183)) * (51539607552000000000000) = (264607337281) * (93750000000) * (549755813888) := rfl
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (37801048183) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0184 : (20615843020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0185 : ((7 : Int) * (75602096695)) * (20615843020800000000000) = (105842935373) * (93750000000) * (1099511627776) := rfl
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (75602096695) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0188 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7 rfl
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0220 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0221 : ((323864493143 : Int) * (1099511627776) - (256394759947) * (1099511627776)) * (274877906944) = (16867433299) * (1099511627776) * (1099511627776) := rfl
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (323864493143) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (256394759947) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16867433299) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0225 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0226 : ((323864493465 : Int) * (1099511627776) - (256394759941) * (1099511627776)) * (274877906944) = (16867433381) * (1099511627776) * (1099511627776) := rfl
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (323864493465) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (256394759941) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (16867433381) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16867433299) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (16867433381) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0230 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0231 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0232 : ((0 : Int) * (16867433299)) * (1) = (0) * (1) * (274877906944) := rfl
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (16867433299) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0235 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0236 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0237 : ((0 : Int) * (16867433381)) * (1) = (0) * (1) * (274877906944) := rfl
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (16867433381) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0240 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0273 : ((256394759941 : Int) * (274877906944) - (49309026813) * (1099511627776)) * (1099511627776) = (59158652689) * (1099511627776) * (274877906944) := rfl
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (256394759941) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (49309026813) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (59158652689) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0277 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0278 : ((256394759947 : Int) * (1099511627776) - (197236107247) * (1099511627776)) * (274877906944) = (14789663175) * (1099511627776) * (1099511627776) := rfl
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (256394759947) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (197236107247) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14789663175) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (59158652689) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (14789663175) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0284 : ((4308106253 : Int) * (59158652689)) * (16492674416640000000000) = (254861761568536164317) * (15000000000) * (1099511627776) := rfl
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (59158652689) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (254861761568536164317) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0287 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0288 : (54975581388800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0289 : ((4308106253 : Int) * (14789663175)) * (54975581388800000000) = (849539205386417777) * (15000000000) * (274877906944) := rfl
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (14789663175) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (849539205386417777) (54975581388800000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0292 : (0 : Int) < (15000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14999999999 rfl
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308106253 rfl
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (254861761568536164317) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (849539205386417777) (54975581388800000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0325 : ((197236107247 : Int) * (137438953472) - (18312388599) * (1099511627776)) * (1099511627776) = (50736998455) * (1099511627776) * (137438953472) := rfl
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (197236107247) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (18312388599) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (50736998455) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0328 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0329 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0330 : ((49309026813 : Int) * (274877906944) - (36624777197) * (274877906944)) * (17179869184) = (792765601) * (274877906944) * (274877906944) := rfl
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (49309026813) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (36624777197) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (792765601) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (50736998455) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (792765601) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0335 : (82463372083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0336 : ((206939134529 : Int) * (50736998455)) * (82463372083200000000000) = (2099894109775382030539) * (375000000000) * (1099511627776) := rfl
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (50736998455) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2099894109775382030539) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0339 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0340 : (6442450944000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0341 : ((206939134529 : Int) * (792765601)) * (6442450944000000000000) = (164054227355302536929) * (375000000000) * (17179869184) := rfl
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (792765601) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (164054227355302536929) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0344 : (0 : Int) < (375000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374999999999 rfl
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206939134529 rfl
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2099894109775382030539) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (164054227355302536929) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0377 : ((36624777197 : Int) * (1099511627776) - (104191020091) * (274877906944)) * (1099511627776) = (42308088697) * (274877906944) * (1099511627776) := rfl
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (36624777197) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (104191020091) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (42308088697) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0382 : ((18312388599 : Int) * (1099511627776) - (104191020087) * (137438953472)) * (1099511627776) = (42308088705) * (137438953472) * (1099511627776) := rfl
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (18312388599) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (104191020087) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (42308088705) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (42308088697) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (42308088705) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0388 : ((5217083837 : Int) * (42308088697)) * (8246337208320000000000) = (220724845715481090389) * (7500000000) * (1099511627776) := rfl
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (42308088697) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (220724845715481090389) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0392 : (549755813888000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0393 : ((5217083837 : Int) * (42308088705)) * (549755813888000000000) = (14714989717147850739) * (7500000000) * (1099511627776) := rfl
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (42308088705) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14714989717147850739) (549755813888000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0396 : (0 : Int) < (7500000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7499999999 rfl
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5217083837 rfl
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (220724845715481090389) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (14714989717147850739) (549755813888000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0428 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0429 : ((104191020087 : Int) * (1099511627776) - (70169798949) * (1099511627776)) * (549755813888) = (17010610569) * (1099511627776) * (1099511627776) := rfl
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (104191020087) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (70169798949) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17010610569) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0432 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0434 : ((104191020091 : Int) * (549755813888) - (35084899471) * (1099511627776)) * (1099511627776) = (34021221149) * (1099511627776) * (549755813888) := rfl
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (104191020091) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (35084899471) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (34021221149) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17010610569) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (34021221149) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0438 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0439 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0440 : ((80414701531 : Int) * (17010610569)) * (17179869184000000000000) = (455967723922069693713) * (93750000000) * (549755813888) := rfl
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17010610569) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (455967723922069693713) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0444 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0445 : ((80414701531 : Int) * (34021221149)) * (103079215104000000000000) = (2735806344416979879119) * (93750000000) * (1099511627776) := rfl
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (34021221149) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2735806344416979879119) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0448 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80414701531 rfl
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (455967723922069693713) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2735806344416979879119) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0480 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0481 : ((35084899471 : Int) * (549755813888) - (22043843309) * (549755813888)) * (274877906944) = (6520528081) * (549755813888) * (549755813888) := rfl
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (35084899471) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (22043843309) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (6520528081) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0484 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0486 : ((70169798949 : Int) * (274877906944) - (11021921571) * (1099511627776)) * (1099511627776) = (26082112665) * (1099511627776) * (274877906944) := rfl
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (70169798949) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (11021921571) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (26082112665) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6520528081) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (26082112665) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0490 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0491 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0492 : ((93749999999 : Int) * (6520528081)) * (25769803776000000000000) = (611299507587229471919) * (93750000000) * (274877906944) := rfl
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6520528081) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (611299507587229471919) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0496 : (6871947673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0497 : ((93749999999 : Int) * (26082112665)) * (6871947673600000000000) = (163013204154511192489) * (93750000000) * (1099511627776) := rfl
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26082112665) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (163013204154511192489) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0500 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (611299507587229471919) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (163013204154511192489) (6871947673600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0532 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0533 : ((11021921571 : Int) * (68719476736) - (1583038311) * (274877906944)) * (274877906944) = (4689768327) * (274877906944) * (68719476736) := rfl
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (11021921571) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1583038311) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (4689768327) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0536 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0537 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0538 : ((22043843309 : Int) * (274877906944) - (6332153243) * (549755813888)) * (549755813888) = (9379536823) * (549755813888) * (274877906944) := rfl
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (22043843309) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (6332153243) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (9379536823) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4689768327) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (9379536823) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0542 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0543 : (8589934592000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0544 : ((93749999999 : Int) * (4689768327)) * (8589934592000000000000) = (146555260217186743891) * (93750000000) * (274877906944) := rfl
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4689768327) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (146555260217186743891) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0547 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0549 : ((93749999999 : Int) * (9379536823)) * (51539607552000000000000) = (879331577146870463177) * (93750000000) * (549755813888) := rfl
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9379536823) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (879331577146870463177) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0552 : (0 : Int) < (93750000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146555260217186743891) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (879331577146870463177) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0577 : ((1088606069871 : Int) * (1099511627776) - (1010403160631) * (549755813888)) * (1099511627776) = (1166808979111) * (549755813888) * (1099511627776) := rfl
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1088606069871) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1010403160631) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1166808979111) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0580 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0582 : ((2177212140401 : Int) * (549755813888) - (505201580275) * (1099511627776)) * (1099511627776) = (1166808979851) * (1099511627776) * (549755813888) := rfl
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (2177212140401) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (505201580275) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1166808979851) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1166808979111) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1166808979851) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0587 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0588 : ((145909140791 : Int) * (1166808979111)) * (206158430208000000000000) = (170248095609309877016801) * (187500000000) * (1099511627776) := rfl
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1166808979111) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (170248095609309877016801) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0592 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0593 : ((145909140791 : Int) * (1166808979851)) * (68719476736000000000000) = (56749365239094213734047) * (187500000000) * (1099511627776) := rfl
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1166808979851) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (56749365239094213734047) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0596 : (0 : Int) < (187500000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187499999999 rfl
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145909140791 rfl
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (170248095609309877016801) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (56749365239094213734047) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0620 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0621 : ((3657701168553 : Int) * (1099511627776) - (2177212140401) * (1099511627776)) * (137438953472) = (185061128519) * (1099511627776) * (1099511627776) := rfl
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (3657701168553) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2177212140401) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (185061128519) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0624 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0625 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0626 : ((228606323035 : Int) * (549755813888) - (1088606069871) * (68719476736)) * (549755813888) = (740244514409) * (68719476736) * (549755813888) := rfl
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (228606323035) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (1088606069871) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (740244514409) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (185061128519) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (740244514409) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0630 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0631 : (41231686041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0632 : ((65207867581 : Int) * (185061128519)) * (41231686041600000000000) = (12067441562857374642539) * (300000000000) * (137438953472) := rfl
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (185061128519) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (12067441562857374642539) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0635 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0636 : (164926744166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0637 : ((65207867581 : Int) * (740244514409)) * (164926744166400000000000) = (48269766273143718474629) * (300000000000) * (549755813888) := rfl
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (740244514409) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (48269766273143718474629) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0640 : (0 : Int) < (300000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299999999999 rfl
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65207867581 rfl
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12067441562857374642539) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (48269766273143718474629) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0665 : ((5386341194443 : Int) * (68719476736) - (228606323035) * (1099511627776)) * (1099511627776) = (1728640025883) * (1099511627776) * (68719476736) := rfl
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (5386341194443) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (228606323035) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (1728640025883) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0669 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0670 : ((5386341194451 : Int) * (1099511627776) - (3657701168553) * (1099511627776)) * (549755813888) = (864320012949) * (1099511627776) * (1099511627776) := rfl
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (5386341194451) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (3657701168553) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (864320012949) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F03.g q11EdgeS004G036082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1728640025883) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (864320012949) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0676 : ((2229178589 : Int) * (1728640025883)) * (549755813888000000000000) = (3853447333786789419087) * (500000000000) * (1099511627776) := rfl
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1728640025883) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3853447333786789419087) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0679 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0680 : (274877906944000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0681 : ((2229178589 : Int) * (864320012949)) * (274877906944000000000000) = (1926723666910113548961) * (500000000000) * (549755813888) := rfl
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (864320012949) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1926723666910113548961) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0684 : (0 : Int) < (500000000000) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499999999999 rfl
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2229178589 rfl
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F03.g q11EdgeS004G036082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3853447333786789419087) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1926723666910113548961) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0709 : ((457441889641 : Int) * (1099511627776) - (5386341194451) * (68719476736)) * (1099511627776) = (1932729039805) * (68719476736) * (1099511627776) := rfl
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (457441889641) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (5386341194451) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1932729039805) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0713 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0714 : ((7319070234269 : Int) * (1099511627776) - (5386341194443) * (1099511627776)) * (549755813888) = (966364519913) * (1099511627776) * (1099511627776) := rfl
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (7319070234269) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5386341194443) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (966364519913) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F04.g q11EdgeS004G036082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1932729039805) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (966364519913) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0719 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0720 : ((0 : Int) * (1932729039805)) * (1) = (0) * (1) * (1099511627776) := rfl
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1932729039805) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0723 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0724 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0725 : ((0 : Int) * (966364519913)) * (1) = (0) * (1) * (549755813888) := rfl
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (966364519913) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0728 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F04.g q11EdgeS004G036082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0733 : (427924296309882880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0734 : (855848592619765760000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0735 : ((478642568989 : Int) * (427924296309882880000000000000000000000000) - (2293698774750178371618521039616276766729357) * (549755813888)) * (855848592619765760000000000000000000000000) = (-3842256600212277771968381951115945867443089) * (549755813888) * (427924296309882880000000000000000000000000) := rfl
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (478642568989) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2293698774750178371618521039616276766729357) (427924296309882880000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3842256600212277771968381951115945867443089) (855848592619765760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0738 : (855848592619765760000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0739 : (1711697185239531520000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0740 : ((957285137997 : Int) * (855848592619765760000000000000000000000000) - (4587397547598613944460745603636706946036491) * (1099511627776)) * (1711697185239531520000000000000000000000000) = (-7684513196591491135484886171014716382307357) * (1099511627776) * (855848592619765760000000000000000000000000) := rfl
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (957285137997) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4587397547598613944460745603636706946036491) (855848592619765760000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7684513196591491135484886171014716382307357) (1711697185239531520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082E0.g q11EdgeS004G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3842256600212277771968381951115945867443089) (855848592619765760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-7684513196591491135484886171014716382307357) (1711697185239531520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0746 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0747 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0748 : ((0 : Int) * (51539607552000000000000) + (264607337281) * (1)) * (51539607552000000000000) = (264607337281) * (1) * (51539607552000000000000) := rfl
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0751 : (20615843020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0752 : (20615843020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0753 : ((0 : Int) * (20615843020800000000000) + (105842935373) * (1)) * (20615843020800000000000) = (105842935373) * (1) * (20615843020800000000000) := rfl
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0757 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0758 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0759 : ((264607337281 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (264607337281) * (51539607552000000000000) * (1) := rfl
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (20615843020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0762 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0763 : (20615843020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0764 : ((105842935373 : Int) * (1) + (0) * (20615843020800000000000)) * (20615843020800000000000) = (105842935373) * (20615843020800000000000) * (1) := rfl
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0770 : ((264607337281 : Int) * (16492674416640000000000) + (254861761568536164317) * (51539607552000000000000)) * (412316860416000000000000) = (6371544041330262806173) * (51539607552000000000000) * (16492674416640000000000) := rfl
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (264607337281) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (254861761568536164317) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6371544041330262806173) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (20615843020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0773 : (54975581388800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0774 : (5153960755200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0775 : ((105842935373 : Int) * (54975581388800000000) + (849539205386417777) * (20615843020800000000000)) * (5153960755200000000000) = (79644300531437400437) * (20615843020800000000000) * (54975581388800000000) := rfl
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (105842935373) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (849539205386417777) (54975581388800000000)) = (Li2Lean.P0.Q11Data.N3.frac (79644300531437400437) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6371544041330262806173) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (79644300531437400437) (5153960755200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0779 : (82463372083200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0780 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0781 : ((6371544041330262806173 : Int) * (82463372083200000000000) + (2099894109775382030539) * (412316860416000000000000)) * (34359738368000000000000) = (1405917882517264413239) * (412316860416000000000000) * (82463372083200000000000) := rfl
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (6371544041330262806173) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2099894109775382030539) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1405917882517264413239) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (5153960755200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0784 : (6442450944000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0785 : (8589934592000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0786 : ((79644300531437400437 : Int) * (6442450944000000000000) + (164054227355302536929) * (5153960755200000000000)) * (8589934592000000000000) = (351479470692799049967) * (5153960755200000000000) * (6442450944000000000000) := rfl
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (79644300531437400437) (5153960755200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (164054227355302536929) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (351479470692799049967) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1405917882517264413239) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (351479470692799049967) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0791 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0792 : ((1405917882517264413239 : Int) * (8246337208320000000000) + (220724845715481090389) * (34359738368000000000000)) * (206158430208000000000000) = (13953628437990613739159) * (34359738368000000000000) * (8246337208320000000000) := rfl
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (1405917882517264413239) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (220724845715481090389) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (13953628437990613739159) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (8589934592000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0795 : (549755813888000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0796 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0797 : ((351479470692799049967 : Int) * (549755813888000000000) + (14714989717147850739) * (8589934592000000000000)) * (68719476736000000000000) = (4651209480185873742111) * (8589934592000000000000) * (549755813888000000000) := rfl
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (351479470692799049967) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14714989717147850739) (549755813888000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4651209480185873742111) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13953628437990613739159) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4651209480185873742111) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0801 : (17179869184000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0802 : (41231686041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0803 : ((13953628437990613739159 : Int) * (17179869184000000000000) + (455967723922069693713) * (206158430208000000000000)) * (41231686041600000000000) = (3885048225011090012743) * (206158430208000000000000) * (17179869184000000000000) := rfl
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (13953628437990613739159) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (455967723922069693713) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3885048225011090012743) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0806 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0807 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0808 : ((4651209480185873742111 : Int) * (103079215104000000000000) + (2735806344416979879119) * (68719476736000000000000)) * (206158430208000000000000) = (19425241129391580984571) * (68719476736000000000000) * (103079215104000000000000) := rfl
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (4651209480185873742111) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2735806344416979879119) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19425241129391580984571) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3885048225011090012743) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (19425241129391580984571) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (41231686041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0812 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0813 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0814 : ((3885048225011090012743 : Int) * (25769803776000000000000) + (611299507587229471919) * (41231686041600000000000)) * (68719476736000000000000) = (8105212395251095279689) * (41231686041600000000000) * (25769803776000000000000) := rfl
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (3885048225011090012743) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (611299507587229471919) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8105212395251095279689) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0817 : (6871947673600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0818 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0819 : ((19425241129391580984571 : Int) * (6871947673600000000000) + (163013204154511192489) * (206158430208000000000000)) * (206158430208000000000000) = (24315637254026916759241) * (206158430208000000000000) * (6871947673600000000000) := rfl
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (19425241129391580984571) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (163013204154511192489) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24315637254026916759241) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8105212395251095279689) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (24315637254026916759241) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0823 : (8589934592000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0824 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0825 : ((8105212395251095279689 : Int) * (8589934592000000000000) + (146555260217186743891) * (68719476736000000000000)) * (68719476736000000000000) = (9277654476988589230817) * (68719476736000000000000) * (8589934592000000000000) := rfl
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (8105212395251095279689) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (146555260217186743891) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9277654476988589230817) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0829 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0830 : ((24315637254026916759241 : Int) * (51539607552000000000000) + (879331577146870463177) * (206158430208000000000000)) * (68719476736000000000000) = (9277654520871466203983) * (206158430208000000000000) * (51539607552000000000000) := rfl
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (24315637254026916759241) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (879331577146870463177) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9277654520871466203983) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9277654476988589230817) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9277654520871466203983) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0834 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0835 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0836 : ((2 : Int) * (9277654476988589230817)) * (34359738368000000000000) = (9277654476988589230817) * (1) * (68719476736000000000000) := rfl
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9277654476988589230817) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9277654476988589230817) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0839 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0840 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0841 : ((2 : Int) * (9277654520871466203983)) * (34359738368000000000000) = (9277654520871466203983) * (1) * (68719476736000000000000) := rfl
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9277654520871466203983) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9277654520871466203983) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0844 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9277654476988589230817) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9277654520871466203983) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (855848592619765760000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0849 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0850 : (219097239710660034560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0851 : ((-3842256600212277771968381951115945867443089 : Int) * (34359738368000000000000) - (9277654520871466203983) * (855848592619765760000000000000000000000000)) * (219097239710660034560000000000000000000000000) = (-1042777293104792304895634529477351193579102659) * (855848592619765760000000000000000000000000) * (34359738368000000000000) := rfl
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-3842256600212277771968381951115945867443089) (855848592619765760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9277654520871466203983) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1042777293104792304895634529477351193579102659) (219097239710660034560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (1711697185239531520000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0854 : (34359738368000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0855 : (219097239710660034560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0856 : ((-7684513196591491135484886171014716382307357 : Int) * (34359738368000000000000) - (9277654476988589230817) * (1711697185239531520000000000000000000000000)) * (219097239710660034560000000000000000000000000) = (-1042777292334337871270889735242669235265419821) * (1711697185239531520000000000000000000000000) * (34359738368000000000000) := rfl
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-7684513196591491135484886171014716382307357) (1711697185239531520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9277654476988589230817) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1042777292334337871270889735242669235265419821) (219097239710660034560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082E0.g q11EdgeS004G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1042777293104792304895634529477351193579102659) (219097239710660034560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1042777292334337871270889735242669235265419821) (219097239710660034560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0862 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0863 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0864 : ((0 : Int) * (206158430208000000000000) + (170248095609309877016801) * (1)) * (206158430208000000000000) = (170248095609309877016801) * (1) * (206158430208000000000000) := rfl
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (170248095609309877016801) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (170248095609309877016801) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0867 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0868 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0869 : ((0 : Int) * (68719476736000000000000) + (56749365239094213734047) * (1)) * (68719476736000000000000) = (56749365239094213734047) * (1) * (68719476736000000000000) := rfl
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (56749365239094213734047) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (56749365239094213734047) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (170248095609309877016801) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (56749365239094213734047) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (206158430208000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0873 : (41231686041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0874 : (8589934592000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0875 : ((170248095609309877016801 : Int) * (41231686041600000000000) + (12067441562857374642539) * (206158430208000000000000)) * (8589934592000000000000) = (9607720975983197926229) * (206158430208000000000000) * (41231686041600000000000) := rfl
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (170248095609309877016801) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (12067441562857374642539) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9607720975983197926229) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (68719476736000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0878 : (164926744166400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0879 : (824633720832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0880 : ((56749365239094213734047 : Int) * (164926744166400000000000) + (48269766273143718474629) * (68719476736000000000000)) * (824633720832000000000000) = (922341214234849157181709) * (68719476736000000000000) * (164926744166400000000000) := rfl
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (56749365239094213734047) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (48269766273143718474629) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (922341214234849157181709) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9607720975983197926229) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (922341214234849157181709) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (8589934592000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0886 : ((9607720975983197926229 : Int) * (549755813888000000000000) + (3853447333786789419087) * (8589934592000000000000)) * (549755813888000000000000) = (618747589796711456697743) * (8589934592000000000000) * (549755813888000000000000) := rfl
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (9607720975983197926229) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3853447333786789419087) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (618747589796711456697743) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (824633720832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0889 : (274877906944000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0890 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0891 : ((922341214234849157181709 : Int) * (274877906944000000000000) + (1926723666910113548961) * (824633720832000000000000)) * (51539607552000000000000) = (58007586577223718614287) * (824633720832000000000000) * (274877906944000000000000) := rfl
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (922341214234849157181709) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1926723666910113548961) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (58007586577223718614287) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F03.g q11EdgeS004G036082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (618747589796711456697743) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (58007586577223718614287) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0895 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0897 : ((618747589796711456697743 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (618747589796711456697743) * (549755813888000000000000) * (1) := rfl
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (618747589796711456697743) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (618747589796711456697743) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0900 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0901 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0902 : ((58007586577223718614287 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (58007586577223718614287) * (51539607552000000000000) * (1) := rfl
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (58007586577223718614287) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (58007586577223718614287) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F03.g q11EdgeS004G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F04.g q11EdgeS004G036082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (618747589796711456697743) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (58007586577223718614287) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (219097239710660034560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0906 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0907 : (657291719131980103680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0908 : ((-1042777293104792304895634529477351193579102659 : Int) * (51539607552000000000000) - (58007586577223718614287) * (219097239710660034560000000000000000000000000)) * (657291719131980103680000000000000000000000000) = (-3868110626476393169735425594271904027514651727) * (219097239710660034560000000000000000000000000) * (51539607552000000000000) := rfl
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-1042777293104792304895634529477351193579102659) (219097239710660034560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (58007586577223718614287) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3868110626476393169735425594271904027514651727) (657291719131980103680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (219097239710660034560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0912 : (3505555835370560552960000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0913 : ((-1042777292334337871270889735242669235265419821 : Int) * (549755813888000000000000) - (618747589796711456697743) * (219097239710660034560000000000000000000000000)) * (3505555835370560552960000000000000000000000000) = (-20629923326582416624910564142715344393885389011) * (219097239710660034560000000000000000000000000) * (549755813888000000000000) := rfl
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-1042777292334337871270889735242669235265419821) (219097239710660034560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (618747589796711456697743) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-20629923326582416624910564142715344393885389011) (3505555835370560552960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082E0.g q11EdgeS004G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F03.g q11EdgeS004G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F04.g q11EdgeS004G036082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3868110626476393169735425594271904027514651727) (657291719131980103680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-20629923326582416624910564142715344393885389011) (3505555835370560552960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (42105348967) * (51539607552000000000000)) * (51539607552000000000000) = (2488325337597333314171) * (51539607552000000000000) * (1099511627776) := rfl
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (42105348967) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2488325337597333314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (42105348889) * (103079215104000000000000)) * (103079215104000000000000) = (4976650682591719454039) * (103079215104000000000000) * (1099511627776) := rfl
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (42105348889) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4976650682591719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS004G036082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2488325337597333314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4976650682591719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0930 : ((2 : Int) * (2488325337597333314171)) * (25769803776000000000000) = (2488325337597333314171) * (1) * (51539607552000000000000) := rfl
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (2488325337597333314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2488325337597333314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0935 : ((2 : Int) * (4976650682591719454039)) * (51539607552000000000000) = (4976650682591719454039) * (1) * (103079215104000000000000) := rfl
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4976650682591719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4976650682591719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0938 : (0 : Int) < (1) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS004G036082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2488325337597333314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4976650682591719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (657291719131980103680000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0944 : (219097239710660034560000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0945 : ((-3868110626476393169735425594271904027514651727 : Int) * (51539607552000000000000) - (4976650682591719454039) * (657291719131980103680000000000000000000000000)) * (219097239710660034560000000000000000000000000) = (-1310526179531293055099511418880719206274415159) * (657291719131980103680000000000000000000000000) * (51539607552000000000000) := rfl
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-3868110626476393169735425594271904027514651727) (657291719131980103680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (4976650682591719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1310526179531293055099511418880719206274415159) (219097239710660034560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (3505555835370560552960000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0949 : (10516667506111681658880000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hN3W0950 : ((-20629923326582416624910564142715344393885389011 : Int) * (25769803776000000000000) - (2488325337597333314171) * (3505555835370560552960000000000000000000000000)) * (10516667506111681658880000000000000000000000000) = (-62905256572117655655462517782084378416031167033) * (3505555835370560552960000000000000000000000000) * (25769803776000000000000) := rfl
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-20629923326582416624910564142715344393885389011) (3505555835370560552960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (2488325337597333314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-62905256572117655655462517782084378416031167033) (10516667506111681658880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082E0.g q11EdgeS004G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F03.g q11EdgeS004G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F04.g q11EdgeS004G036082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS004G036082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1310526179531293055099511418880719206274415159) (219097239710660034560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-62905256572117655655462517782084378416031167033) (10516667506111681658880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS004G036082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1310526179531293055099511418880719206274415159) (219097239710660034560000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-62905256572117655655462517782084378416031167033) (10516667506111681658880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS004G036082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082E0.g q11EdgeS004G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F03.g q11EdgeS004G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F04.g q11EdgeS004G036082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS004G036082FS48.v))) q11EdgeS004G036082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082E0.g q11EdgeS004G036082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS004G036082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F00.g q11EdgeS004G036082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P00.g q11EdgeS004G036082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P01.g q11EdgeS004G036082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P02.g q11EdgeS004G036082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P03.g q11EdgeS004G036082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P04.g q11EdgeS004G036082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P05.g q11EdgeS004G036082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P06.g q11EdgeS004G036082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082P07.g q11EdgeS004G036082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F01.g q11EdgeS004G036082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F02.g q11EdgeS004G036082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F03.g q11EdgeS004G036082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS004G036082F04.g q11EdgeS004G036082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS004G036082FS48.v))) = q11EdgeS004G036082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS004G036082DCore_exact : q11DIcore q11EdgeS004G036082Xp q11EdgeS004G036082Yp q11EdgeS004G036082PE q11EdgeS004G036082FE q11EdgeS004G036082E0 q11EdgeS004G036082E2 q11LiteralS004G036082FS48 = q11EdgeS004G036082D := by
  refine q11DICore082_exact q11EdgeS004G036082Xp q11EdgeS004G036082Yp q11EdgeS004G036082PE q11EdgeS004G036082FE q11EdgeS004G036082E0 q11EdgeS004G036082E2 q11LiteralS004G036082FS48 q11EdgeGlobals082L11 q11EdgeS004G036082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS004G036082Xp = N3.frac (-5927157525000) (5223685257689) := rfl
  have hBridge6 : q11EdgeS004G036082Yp = N3.frac (550907423645469) (1044737051537800) := rfl
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := rfl
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := rfl
  have hBridge9 : q11LiteralS004G036082FS48.c0 = N3.frac (-16130025445055356273683953251765308321227035058214832601032560561426195442572252858695801785359135083783129197736356273418316066208929315193683185350572232561402488156110046428245530008830842350046546674587774150811051356854688045374187107058086565113827011310379049903081116681765070935828512902577534462005535400922639213826157011650589488636929974084235340576353156163516811000326755308440895188490422429440986429094544802512255444105176602610815478360122456462005119696962969151570539663328642119516425376788699739324039930042408050140293180795892782599586903803249753382949584344810039976123110956751912319) (29033278098551862143138067077770800883077511889876388831678052487708665236579038345085387465204112274083178244313074842165898015919949592082545553973664700286269037492309662212373072103600726581288518702891705696011218754936424202861249925726190646542059482622193793532990711501648563835130277179444408767253543190514093039147042200677179352389932793543215934887360094454975995564947101764055118309778662371386557378845262882601212924808210007889030516745835175118206015228606641937078912478967943310603027132673793061161175841394274007310627209636141210810422905543790434249177491897435955551876889043248087681) := rfl
  have hBridge10 : q11LiteralS004G036082FS48.c1 = N3.frac (-150736633290789620169495880228247243935602686884003482505424897443914653128072334206941261888263374930370094674456726666850216546896396169234926916799222997109311660451237363362529381839667602999092929168891653480504840518049292612595124604297886222729434109105003843021576578375263397951277359418932282421844568514358981362420106817855600782673493576432867685763702547286024851429307175059488672789385683468311212029582350162240570750373474164584151100028364944639583280628267301415570408246789840636649831181799702587123383652266672276195739614437350127638776536509685213339463193955748608393195421321338042673039056897959) (151660706785790283936908977726250533214598661455829905584560929255542106471497610066463174327883153745426674743364662955691311980178895709313602406268003947834562229181397600209624576995702138736545747826171955698129112341315024802935484729379648297938399505258080403801877046533332534325429268058992062505221075585938901317582938302806529275690676222649185566189850660191976663400990022414021967165615534078030116801743901438157663891750731875962639097783852846454866429694833944631507013056625538745217717553524561498268776962615889610927488365436381324719836447872583041204727937998556449035379977349483047563480951429209) := rfl
  have hBridge11 : q11LiteralS004G036082FS48.s0 = N3.frac (24140288239574066600291068776543967285983158017566527896332482026673489442347728665335197928145059195010926631908769782870750915832213866852587295185963736323580553262924237279573159029574104994711972242159361421043889038524772234241811167855994965512222053043379981275609411270203843281389273348013493595034191834764546307255618803260329871226035974422053233054100516292079847804324098304369898384423971350056551633779274998738522563894008156626445725903018285297540323270528638473074457922267699464517911068743817118938997678757878588660073638287442899832572691006088329337901579157407397203148093444000000000) (29033278098551862143138067077770800883077511889876388831678052487708665236579038345085387465204112274083178244313074842165898015919949592082545553973664700286269037492309662212373072103600726581288518702891705696011218754936424202861249925726190646542059482622193793532990711501648563835130277179444408767253543190514093039147042200677179352389932793543215934887360094454975995564947101764055118309778662371386557378845262882601212924808210007889030516745835175118206015228606641937078912478967943310603027132673793061161175841394274007310627209636141210810422905543790434249177491897435955551876889043248087681) := rfl
  have hBridge12 : q11LiteralS004G036082FS48.s1 = N3.frac (-16716380197981543908963210222546916782709962994056980360362668330676142406659536124715883837981966967470344564497334953597195133112962326835981950299103106814392665333227322675745521995255760424533044804280068051557999421728254239647911594415800198450256431199486395663475268859757218556841577904119182897768734314459912932402773709043930458560869376878547755308753910379892117446617115270001260651004986565731270557936303246816200121882816042277283213582754360139756660919644492672038349357496592663107732833564114102297770104786054186157142721326105325054148839203734620998708153111916664861575651707252042811039250000000) (151660706785790283936908977726250533214598661455829905584560929255542106471497610066463174327883153745426674743364662955691311980178895709313602406268003947834562229181397600209624576995702138736545747826171955698129112341315024802935484729379648297938399505258080403801877046533332534325429268058992062505221075585938901317582938302806529275690676222649185566189850660191976663400990022414021967165615534078030116801743901438157663891750731875962639097783852846454866429694833944631507013056625538745217717553524561498268776962615889610927488365436381324719836447872583041204727937998556449035379977349483047563480951429209) := rfl
  have hBridge13 : q11LiteralS004G036082FS48.v.lo = N3.frac (42105348889) (1099511627776) := rfl
  have hBridge14 : q11LiteralS004G036082FS48.v.hi = N3.frac (42105348967) (1099511627776) := rfl
  have hBridge15 : q11LiteralS004G036082FS48.d.lo = N3.frac (4094268425) (8589934592) := rfl
  have hBridge16 : q11LiteralS004G036082FS48.d.hi = N3.frac (524066359227) (1099511627776) := rfl
  have hBridge17 : q11EdgeS004G036082P00.g.lo = N3.frac (399466589831) (1099511627776) := rfl
  have hBridge18 : q11EdgeS004G036082P00.g.hi = N3.frac (199733294919) (549755813888) := rfl
  have hBridge19 : q11EdgeS004G036082P00.l.lo = N3.frac (1273553501891) (2199023255552) := rfl
  have hBridge20 : q11EdgeS004G036082P00.l.hi = N3.frac (159194187737) (274877906944) := rfl
  have hBridge21 : q11EdgeS004G036082P00.a.lo = N3.frac (66304174971) (68719476736) := rfl
  have hBridge22 : q11EdgeS004G036082P00.a.hi = N3.frac (530433399769) (549755813888) := rfl
  have hBridge23 : (q11EdgeS004G036082PE.getD 0 dflt).g.lo = q11EdgeS004G036082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS004G036082PE.getD 0 dflt).g.lo = N3.frac (399466589831) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS004G036082PE.getD 0 dflt).g.hi = q11EdgeS004G036082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS004G036082PE.getD 0 dflt).g.hi = N3.frac (199733294919) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS004G036082PE.getD 0 dflt).l.lo = q11EdgeS004G036082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS004G036082PE.getD 0 dflt).l.lo = N3.frac (1273553501891) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS004G036082PE.getD 0 dflt).l.hi = q11EdgeS004G036082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS004G036082PE.getD 0 dflt).l.hi = N3.frac (159194187737) (274877906944) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS004G036082PE.getD 0 dflt).a.lo = q11EdgeS004G036082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS004G036082PE.getD 0 dflt).a.lo = N3.frac (66304174971) (68719476736) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS004G036082PE.getD 0 dflt).a.hi = q11EdgeS004G036082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS004G036082PE.getD 0 dflt).a.hi = N3.frac (530433399769) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (5223685257689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5223685257688 rfl
  have hInt36 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt37 : (-5927157525000 : Int) * 1 < (0 : Int) * 5223685257689 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5927157524999 rfl
  have hBridge38 : q11EdgeS004G036082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (-5927157525000 : Int) * (159194187737 : Int) * (179484458770972700311552 : Int) = (-117946128472702783865625 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) = N3.frac (-117946128472702783865625) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (-5927157525000 : Int) * (1273553501891 : Int) * (1435875670167781602492416 : Int) = (-943569027777917797471875 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge48 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) = N3.frac (-943569027777917797471875) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt50 : 0 < (1044737051537800 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1044737051537799 rfl
  have hInt51 : (0 : Int) * 1044737051537800 ≤ (550907423645469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550907423645469 rfl
  have hBridge52 : (0 : Rat) ≤ q11EdgeS004G036082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : (550907423645469 : Int) * (66304174971 : Int) * (71793783508389080124620800 : Int) = (36527462210211999247356399 : Int) * 1044737051537800 * 68719476736 := rfl
  have hBridge57 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo) = N3.frac (36527462210211999247356399) (71793783508389080124620800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : (550907423645469 : Int) * (530433399769 : Int) * (574350268067112640996966400 : Int) = (292219697682246901402496661 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge62 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi) = N3.frac (292219697682246901402496661) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : ((-117946128472702783865625 : Int) * 71793783508389080124620800 + (36527462210211999247356399 : Int) * 179484458770972700311552) * (71793783508389080124620800 : Int) = (-10650989178869114298893601 : Int) * 179484458770972700311552 * 71793783508389080124620800 := rfl
  have hBridge67 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) = N3.frac (-10650989178869114298893601) (71793783508389080124620800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : ((-943569027777917797471875 : Int) * 574350268067112640996966400 + (292219697682246901402496661 : Int) * 1435875670167781602492416) * (574350268067112640996966400 : Int) = (-85207913428920217586253339 : Int) * 1435875670167781602492416 * 574350268067112640996966400 := rfl
  have hBridge72 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) = N3.frac (-85207913428920217586253339) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS004G036082P01.g.lo = N3.frac (323864493143) (1099511627776) := rfl
  have hBridge74 : q11EdgeS004G036082P01.g.hi = N3.frac (323864493465) (1099511627776) := rfl
  have hBridge75 : q11EdgeS004G036082P01.l.lo = N3.frac (572559617895) (1099511627776) := rfl
  have hBridge76 : q11EdgeS004G036082P01.l.hi = N3.frac (572559618133) (1099511627776) := rfl
  have hBridge77 : q11EdgeS004G036082P01.a.lo = N3.frac (1014350241555) (1099511627776) := rfl
  have hBridge78 : q11EdgeS004G036082P01.a.hi = N3.frac (1014350241557) (1099511627776) := rfl
  have hBridge79 : (q11EdgeS004G036082PE.getD 1 dflt).g.lo = q11EdgeS004G036082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS004G036082PE.getD 1 dflt).g.lo = N3.frac (323864493143) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS004G036082PE.getD 1 dflt).g.hi = q11EdgeS004G036082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS004G036082PE.getD 1 dflt).g.hi = N3.frac (323864493465) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS004G036082PE.getD 1 dflt).l.lo = q11EdgeS004G036082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS004G036082PE.getD 1 dflt).l.lo = N3.frac (572559617895) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS004G036082PE.getD 1 dflt).l.hi = q11EdgeS004G036082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS004G036082PE.getD 1 dflt).l.hi = N3.frac (572559618133) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS004G036082PE.getD 1 dflt).a.lo = q11EdgeS004G036082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS004G036082PE.getD 1 dflt).a.lo = N3.frac (1014350241555) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS004G036082PE.getD 1 dflt).a.hi = q11EdgeS004G036082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS004G036082PE.getD 1 dflt).a.hi = N3.frac (1014350241557) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-5927157525000 : Int) * (572559618133 : Int) * (717937835083890801246208 : Int) = (-424206381141017175103125 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge95 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) = N3.frac (-424206381141017175103125) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-5927157525000 : Int) * (572559617895 : Int) * (717937835083890801246208 : Int) = (-424206380964684238734375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge100 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) = N3.frac (-424206380964684238734375) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (550907423645469 : Int) * (1014350241555 : Int) * (229740107226845056398786560 : Int) = (111762615649844839766252859 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge105 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo) = N3.frac (111762615649844839766252859) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (550907423645469 : Int) * (1014350241557 : Int) * (1148700536134225281993932800 : Int) = (558813078250326013678555233 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge110 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi) = N3.frac (558813078250326013678555233) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt112 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : ((-424206381141017175103125 : Int) * 229740107226845056398786560 + (111762615649844839766252859 : Int) * 717937835083890801246208) * (229740107226845056398786560 : Int) = (-23983426315280656266747141 : Int) * 717937835083890801246208 * 229740107226845056398786560 := rfl
  have hBridge115 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) = N3.frac (-23983426315280656266747141) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt117 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt118 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt119 : ((-424206380964684238734375 : Int) * 1148700536134225281993932800 + (558813078250326013678555233 : Int) * 717937835083890801246208) * (1148700536134225281993932800 : Int) = (-119917131293168768296444767 : Int) * 717937835083890801246208 * 1148700536134225281993932800 := rfl
  have hBridge120 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) = N3.frac (-119917131293168768296444767) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS004G036082P02.g.lo = N3.frac (256394759941) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G036082P02.g.hi = N3.frac (256394759947) (1099511627776) := rfl
  have hBridge123 : q11EdgeS004G036082P02.l.lo = N3.frac (506714426077) (1099511627776) := rfl
  have hBridge124 : q11EdgeS004G036082P02.l.hi = N3.frac (506714426079) (1099511627776) := rfl
  have hBridge125 : q11EdgeS004G036082P02.a.lo = N3.frac (480994176137) (549755813888) := rfl
  have hBridge126 : q11EdgeS004G036082P02.a.hi = N3.frac (240497088069) (274877906944) := rfl
  have hBridge127 : (q11EdgeS004G036082PE.getD 2 dflt).g.lo = q11EdgeS004G036082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS004G036082PE.getD 2 dflt).g.lo = N3.frac (256394759941) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS004G036082PE.getD 2 dflt).g.hi = q11EdgeS004G036082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS004G036082PE.getD 2 dflt).g.hi = N3.frac (256394759947) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS004G036082PE.getD 2 dflt).l.lo = q11EdgeS004G036082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS004G036082PE.getD 2 dflt).l.lo = N3.frac (506714426077) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS004G036082PE.getD 2 dflt).l.hi = q11EdgeS004G036082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS004G036082PE.getD 2 dflt).l.hi = N3.frac (506714426079) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS004G036082PE.getD 2 dflt).a.lo = q11EdgeS004G036082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS004G036082PE.getD 2 dflt).a.lo = N3.frac (480994176137) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS004G036082PE.getD 2 dflt).a.hi = q11EdgeS004G036082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS004G036082PE.getD 2 dflt).a.hi = N3.frac (240497088069) (274877906944) := hBridge137.trans hBridge126
  have hInt139 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt140 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt141 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt142 : (-5927157525000 : Int) * (506714426079 : Int) * (717937835083890801246208 : Int) = (-375422027945025136809375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge143 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) = N3.frac (-375422027945025136809375) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt145 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt146 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt147 : (-5927157525000 : Int) * (506714426077 : Int) * (717937835083890801246208 : Int) = (-375422027943543347428125 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge148 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) = N3.frac (-375422027943543347428125) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt150 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt151 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt152 : (550907423645469 : Int) * (480994176137 : Int) * (574350268067112640996966400 : Int) = (264983262364109594827973253 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge153 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo) = N3.frac (264983262364109594827973253) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt155 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt156 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt157 : (550907423645469 : Int) * (240497088069 : Int) * (287175134033556320498483200 : Int) = (132491631182330251125809361 : Int) * 1044737051537800 * 274877906944 := rfl
  have hBridge158 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi) = N3.frac (132491631182330251125809361) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt160 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt161 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt162 : ((-375422027945025136809375 : Int) * 574350268067112640996966400 + (264983262364109594827973253 : Int) * 717937835083890801246208) * (574350268067112640996966400 : Int) = (-35354359991910514619526747 : Int) * 717937835083890801246208 * 574350268067112640996966400 := rfl
  have hBridge163 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) = N3.frac (-35354359991910514619526747) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt165 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt166 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt167 : ((-375422027943543347428125 : Int) * 287175134033556320498483200 + (132491631182330251125809361 : Int) * 717937835083890801246208) * (287175134033556320498483200 : Int) = (-17677179995087087845440639 : Int) * 717937835083890801246208 * 287175134033556320498483200 := rfl
  have hBridge168 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) = N3.frac (-17677179995087087845440639) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS004G036082P03.g.lo = N3.frac (197236107247) (1099511627776) := rfl
  have hBridge170 : q11EdgeS004G036082P03.g.hi = N3.frac (49309026813) (274877906944) := rfl
  have hBridge171 : q11EdgeS004G036082P03.l.lo = N3.frac (219835963283) (549755813888) := rfl
  have hBridge172 : q11EdgeS004G036082P03.l.hi = N3.frac (439671926567) (1099511627776) := rfl
  have hBridge173 : q11EdgeS004G036082P03.a.lo = N3.frac (225723384897) (274877906944) := rfl
  have hBridge174 : q11EdgeS004G036082P03.a.hi = N3.frac (451446769795) (549755813888) := rfl
  have hBridge175 : (q11EdgeS004G036082PE.getD 3 dflt).g.lo = q11EdgeS004G036082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS004G036082PE.getD 3 dflt).g.lo = N3.frac (197236107247) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS004G036082PE.getD 3 dflt).g.hi = q11EdgeS004G036082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS004G036082PE.getD 3 dflt).g.hi = N3.frac (49309026813) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS004G036082PE.getD 3 dflt).l.lo = q11EdgeS004G036082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS004G036082PE.getD 3 dflt).l.lo = N3.frac (219835963283) (549755813888) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS004G036082PE.getD 3 dflt).l.hi = q11EdgeS004G036082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS004G036082PE.getD 3 dflt).l.hi = N3.frac (439671926567) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS004G036082PE.getD 3 dflt).a.lo = q11EdgeS004G036082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS004G036082PE.getD 3 dflt).a.lo = N3.frac (225723384897) (274877906944) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS004G036082PE.getD 3 dflt).a.hi = q11EdgeS004G036082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS004G036082PE.getD 3 dflt).a.hi = N3.frac (451446769795) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt188 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt189 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt190 : (-5927157525000 : Int) * (439671926567 : Int) * (717937835083890801246208 : Int) = (-325750596010355183334375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge191 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) = N3.frac (-325750596010355183334375) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt193 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt194 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt195 : (-5927157525000 : Int) * (219835963283 : Int) * (358968917541945400623104 : Int) = (-162875298004807144321875 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge196 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) = N3.frac (-162875298004807144321875) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt198 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt199 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt200 : (550907423645469 : Int) * (225723384897 : Int) * (287175134033556320498483200 : Int) = (124352688430140837957081693 : Int) * 1044737051537800 * 274877906944 := rfl
  have hBridge201 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo) = N3.frac (124352688430140837957081693) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt203 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt204 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt205 : (550907423645469 : Int) * (451446769795 : Int) * (114870053613422528199393280 : Int) = (49741075372166516667561771 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge206 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi) = N3.frac (49741075372166516667561771) (114870053613422528199393280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt208 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt209 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt210 : ((-325750596010355183334375 : Int) * 287175134033556320498483200 + (124352688430140837957081693 : Int) * 717937835083890801246208) * (287175134033556320498483200 : Int) = (-5947549974001235376668307 : Int) * 717937835083890801246208 * 287175134033556320498483200 := rfl
  have hBridge211 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) = N3.frac (-5947549974001235376668307) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt213 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt214 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt215 : ((-162875298004807144321875 : Int) * 114870053613422528199393280 + (49741075372166516667561771 : Int) * 358968917541945400623104) * (114870053613422528199393280 : Int) = (-2379019989371769515438229 : Int) * 358968917541945400623104 * 114870053613422528199393280 := rfl
  have hBridge216 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) = N3.frac (-2379019989371769515438229) (114870053613422528199393280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS004G036082P04.g.lo = N3.frac (36624777197) (274877906944) := rfl
  have hBridge218 : q11EdgeS004G036082P04.g.hi = N3.frac (18312388599) (137438953472) := rfl
  have hBridge219 : q11EdgeS004G036082P04.l.lo = N3.frac (372104243957) (1099511627776) := rfl
  have hBridge220 : q11EdgeS004G036082P04.l.hi = N3.frac (186052121979) (549755813888) := rfl
  have hBridge221 : q11EdgeS004G036082P04.a.lo = N3.frac (836093467455) (1099511627776) := rfl
  have hBridge222 : q11EdgeS004G036082P04.a.hi = N3.frac (836093467457) (1099511627776) := rfl
  have hBridge223 : (q11EdgeS004G036082PE.getD 4 dflt).g.lo = q11EdgeS004G036082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS004G036082PE.getD 4 dflt).g.lo = N3.frac (36624777197) (274877906944) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS004G036082PE.getD 4 dflt).g.hi = q11EdgeS004G036082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS004G036082PE.getD 4 dflt).g.hi = N3.frac (18312388599) (137438953472) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS004G036082PE.getD 4 dflt).l.lo = q11EdgeS004G036082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS004G036082PE.getD 4 dflt).l.lo = N3.frac (372104243957) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS004G036082PE.getD 4 dflt).l.hi = q11EdgeS004G036082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS004G036082PE.getD 4 dflt).l.hi = N3.frac (186052121979) (549755813888) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS004G036082PE.getD 4 dflt).a.lo = q11EdgeS004G036082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS004G036082PE.getD 4 dflt).a.lo = N3.frac (836093467455) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS004G036082PE.getD 4 dflt).a.hi = q11EdgeS004G036082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS004G036082PE.getD 4 dflt).a.hi = N3.frac (836093467457) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt236 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt237 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt238 : (-5927157525000 : Int) * (186052121979 : Int) * (358968917541945400623104 : Int) = (-137845029353755967746875 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge239 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) = N3.frac (-137845029353755967746875) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt241 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt242 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt243 : (-5927157525000 : Int) * (372104243957 : Int) * (717937835083890801246208 : Int) = (-275690058706771040803125 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge244 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) = N3.frac (-275690058706771040803125) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt246 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt247 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt248 : (550907423645469 : Int) * (836093467455 : Int) * (229740107226845056398786560 : Int) = (92122019616488166561942279 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge249 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo) = N3.frac (92122019616488166561942279) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt251 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt252 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt253 : (550907423645469 : Int) * (836093467457 : Int) * (1148700536134225281993932800 : Int) = (460610098083542647657002333 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge254 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi) = N3.frac (460610098083542647657002333) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt256 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt257 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt258 : ((-137845029353755967746875 : Int) * 229740107226845056398786560 + (92122019616488166561942279 : Int) * 358968917541945400623104) * (229740107226845056398786560 : Int) = (3901200830084347203942279 : Int) * 358968917541945400623104 * 229740107226845056398786560 := rfl
  have hBridge259 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) = N3.frac (3901200830084347203942279) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt261 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt262 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt263 : ((-275690058706771040803125 : Int) * 1148700536134225281993932800 + (460610098083542647657002333 : Int) * 717937835083890801246208) * (1148700536134225281993932800 : Int) = (19506004152708982372002333 : Int) * 717937835083890801246208 * 1148700536134225281993932800 := rfl
  have hBridge264 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) = N3.frac (19506004152708982372002333) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS004G036082P05.g.lo = N3.frac (104191020087) (1099511627776) := rfl
  have hBridge266 : q11EdgeS004G036082P05.g.hi = N3.frac (104191020091) (1099511627776) := rfl
  have hBridge267 : q11EdgeS004G036082P05.l.lo = N3.frac (305006970287) (1099511627776) := rfl
  have hBridge268 : q11EdgeS004G036082P05.l.hi = N3.frac (610013940577) (2199023255552) := rfl
  have hBridge269 : q11EdgeS004G036082P05.a.lo = N3.frac (380288441537) (549755813888) := rfl
  have hBridge270 : q11EdgeS004G036082P05.a.hi = N3.frac (190144220769) (274877906944) := rfl
  have hBridge271 : (q11EdgeS004G036082PE.getD 5 dflt).g.lo = q11EdgeS004G036082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS004G036082PE.getD 5 dflt).g.lo = N3.frac (104191020087) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS004G036082PE.getD 5 dflt).g.hi = q11EdgeS004G036082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS004G036082PE.getD 5 dflt).g.hi = N3.frac (104191020091) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS004G036082PE.getD 5 dflt).l.lo = q11EdgeS004G036082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS004G036082PE.getD 5 dflt).l.lo = N3.frac (305006970287) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS004G036082PE.getD 5 dflt).l.hi = q11EdgeS004G036082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS004G036082PE.getD 5 dflt).l.hi = N3.frac (610013940577) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS004G036082PE.getD 5 dflt).a.lo = q11EdgeS004G036082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS004G036082PE.getD 5 dflt).a.lo = N3.frac (380288441537) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS004G036082PE.getD 5 dflt).a.hi = q11EdgeS004G036082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS004G036082PE.getD 5 dflt).a.hi = N3.frac (190144220769) (274877906944) := hBridge281.trans hBridge270
  have hInt283 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt284 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt285 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt286 : (-5927157525000 : Int) * (610013940577 : Int) * (1435875670167781602492416 : Int) = (-451956089780733548990625 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge287 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) = N3.frac (-451956089780733548990625) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt289 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt290 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt291 : (-5927157525000 : Int) * (305006970287 : Int) * (717937835083890801246208 : Int) = (-225978044889255432459375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge292 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) = N3.frac (-225978044889255432459375) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt294 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt295 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt296 : (550907423645469 : Int) * (380288441537 : Int) * (574350268067112640996966400 : Int) = (209503725569299229221445853 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge297 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo) = N3.frac (209503725569299229221445853) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt299 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt300 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt301 : (550907423645469 : Int) * (190144220769 : Int) * (287175134033556320498483200 : Int) = (104751862784925068322545661 : Int) * 1044737051537800 * 274877906944 := rfl
  have hBridge302 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi) = N3.frac (104751862784925068322545661) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt304 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt305 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt306 : ((-451956089780733548990625 : Int) * 574350268067112640996966400 + (209503725569299229221445853 : Int) * 1435875670167781602492416) * (574350268067112640996966400 : Int) = (28721289657005809625195853 : Int) * 1435875670167781602492416 * 574350268067112640996966400 := rfl
  have hBridge307 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) = N3.frac (28721289657005809625195853) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt309 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt310 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt311 : ((-225978044889255432459375 : Int) * 287175134033556320498483200 + (104751862784925068322545661 : Int) * 717937835083890801246208) * (287175134033556320498483200 : Int) = (14360644829222895338795661 : Int) * 717937835083890801246208 * 287175134033556320498483200 := rfl
  have hBridge312 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) = N3.frac (14360644829222895338795661) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS004G036082P06.g.lo = N3.frac (35084899471) (549755813888) := rfl
  have hBridge314 : q11EdgeS004G036082P06.g.hi = N3.frac (70169798949) (1099511627776) := rfl
  have hBridge315 : q11EdgeS004G036082P06.l.lo = N3.frac (479575404219) (2199023255552) := rfl
  have hBridge316 : q11EdgeS004G036082P06.l.hi = N3.frac (59946925529) (274877906944) := rfl
  have hBridge317 : q11EdgeS004G036082P06.a.lo = N3.frac (337692424573) (549755813888) := rfl
  have hBridge318 : q11EdgeS004G036082P06.a.hi = N3.frac (168846212287) (274877906944) := rfl
  have hBridge319 : (q11EdgeS004G036082PE.getD 6 dflt).g.lo = q11EdgeS004G036082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS004G036082PE.getD 6 dflt).g.lo = N3.frac (35084899471) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS004G036082PE.getD 6 dflt).g.hi = q11EdgeS004G036082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS004G036082PE.getD 6 dflt).g.hi = N3.frac (70169798949) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS004G036082PE.getD 6 dflt).l.lo = q11EdgeS004G036082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS004G036082PE.getD 6 dflt).l.lo = N3.frac (479575404219) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS004G036082PE.getD 6 dflt).l.hi = q11EdgeS004G036082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS004G036082PE.getD 6 dflt).l.hi = N3.frac (59946925529) (274877906944) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS004G036082PE.getD 6 dflt).a.lo = q11EdgeS004G036082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS004G036082PE.getD 6 dflt).a.lo = N3.frac (337692424573) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS004G036082PE.getD 6 dflt).a.hi = q11EdgeS004G036082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS004G036082PE.getD 6 dflt).a.hi = N3.frac (168846212287) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt332 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt333 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt334 : (-5927157525000 : Int) * (59946925529 : Int) * (179484458770972700311552 : Int) = (-44414358843728369465625 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge335 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) = N3.frac (-44414358843728369465625) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt337 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt338 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt339 : (-5927157525000 : Int) * (479575404219 : Int) * (1435875670167781602492416 : Int) = (-355314870740195324746875 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge340 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) = N3.frac (-355314870740195324746875) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt342 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt343 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt344 : (550907423645469 : Int) * (337692424573 : Int) * (574350268067112640996966400 : Int) = (186037263606103296975709737 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge345 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo) = N3.frac (186037263606103296975709737) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt347 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt348 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt349 : (550907423645469 : Int) * (168846212287 : Int) * (287175134033556320498483200 : Int) = (93018631803327102199677603 : Int) * 1044737051537800 * 274877906944 := rfl
  have hBridge350 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi) = N3.frac (93018631803327102199677603) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt352 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt353 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt354 : ((-44414358843728369465625 : Int) * 574350268067112640996966400 + (186037263606103296975709737 : Int) * 179484458770972700311552) * (574350268067112640996966400 : Int) = (43911315306172514685709737 : Int) * 179484458770972700311552 * 574350268067112640996966400 := rfl
  have hBridge355 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) = N3.frac (43911315306172514685709737) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt357 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt358 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt359 : ((-355314870740195324746875 : Int) * 287175134033556320498483200 + (93018631803327102199677603 : Int) * 1435875670167781602492416) * (287175134033556320498483200 : Int) = (21955657655288037250302603 : Int) * 1435875670167781602492416 * 287175134033556320498483200 := rfl
  have hBridge360 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) = N3.frac (21955657655288037250302603) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS004G036082P07.g.lo = N3.frac (11021921571) (274877906944) := rfl
  have hBridge362 : q11EdgeS004G036082P07.g.hi = N3.frac (22043843309) (549755813888) := rfl
  have hBridge363 : q11EdgeS004G036082P07.l.lo = N3.frac (178339427523) (1099511627776) := rfl
  have hBridge364 : q11EdgeS004G036082P07.l.hi = N3.frac (356678856167) (2199023255552) := rfl
  have hBridge365 : q11EdgeS004G036082P07.a.lo = N3.frac (72470732609) (137438953472) := rfl
  have hBridge366 : q11EdgeS004G036082P07.a.hi = N3.frac (289882930437) (549755813888) := rfl
  have hBridge367 : (q11EdgeS004G036082PE.getD 7 dflt).g.lo = q11EdgeS004G036082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS004G036082PE.getD 7 dflt).g.lo = N3.frac (11021921571) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS004G036082PE.getD 7 dflt).g.hi = q11EdgeS004G036082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS004G036082PE.getD 7 dflt).g.hi = N3.frac (22043843309) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS004G036082PE.getD 7 dflt).l.lo = q11EdgeS004G036082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS004G036082PE.getD 7 dflt).l.lo = N3.frac (178339427523) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS004G036082PE.getD 7 dflt).l.hi = q11EdgeS004G036082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS004G036082PE.getD 7 dflt).l.hi = N3.frac (356678856167) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS004G036082PE.getD 7 dflt).a.lo = q11EdgeS004G036082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS004G036082PE.getD 7 dflt).a.lo = N3.frac (72470732609) (137438953472) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS004G036082PE.getD 7 dflt).a.hi = q11EdgeS004G036082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS004G036082PE.getD 7 dflt).a.hi = N3.frac (289882930437) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt380 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt381 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt382 : (-5927157525000 : Int) * (356678856167 : Int) * (1435875670167781602492416 : Int) = (-264261470792328338334375 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge383 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) = N3.frac (-264261470792328338334375) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt385 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt386 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt387 : (-5927157525000 : Int) * (178339427523 : Int) * (717937835083890801246208 : Int) = (-132130734980892695071875 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge388 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) = N3.frac (-132130734980892695071875) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt390 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt391 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt392 : (550907423645469 : Int) * (72470732609 : Int) * (143587567016778160249241600 : Int) = (39924664591323867913398621 : Int) * 1044737051537800 * 137438953472 := rfl
  have hBridge393 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo) = N3.frac (39924664591323867913398621) (143587567016778160249241600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt395 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt396 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt397 : (550907423645469 : Int) * (289882930437 : Int) * (574350268067112640996966400 : Int) = (159698658365846379077239953 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge398 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi) = N3.frac (159698658365846379077239953) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt400 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt401 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt402 : ((-264261470792328338334375 : Int) * 143587567016778160249241600 + (39924664591323867913398621 : Int) * 1435875670167781602492416) * (143587567016778160249241600 : Int) = (13498517512091034079961121 : Int) * 1435875670167781602492416 * 143587567016778160249241600 := rfl
  have hBridge403 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) = N3.frac (13498517512091034079961121) (143587567016778160249241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt405 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt406 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt407 : ((-132130734980892695071875 : Int) * 574350268067112640996966400 + (159698658365846379077239953 : Int) * 717937835083890801246208) * (574350268067112640996966400 : Int) = (53994070381132223019739953 : Int) * 717937835083890801246208 * 574350268067112640996966400 := rfl
  have hBridge408 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) = N3.frac (53994070381132223019739953) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS004G036082P08.g.lo = N3.frac (6332153243) (274877906944) := rfl
  have hBridge410 : q11EdgeS004G036082P08.g.hi = N3.frac (1583038311) (68719476736) := rfl
  have hBridge411 : q11EdgeS004G036082P08.l.lo = N3.frac (246114275567) (2199023255552) := rfl
  have hBridge412 : q11EdgeS004G036082P08.l.hi = N3.frac (123057137785) (1099511627776) := rfl
  have hBridge413 : q11EdgeS004G036082P08.a.lo = N3.frac (473405120023) (1099511627776) := rfl
  have hBridge414 : q11EdgeS004G036082P08.a.hi = N3.frac (473405120025) (1099511627776) := rfl
  have hBridge415 : (q11EdgeS004G036082PE.getD 8 dflt).g.lo = q11EdgeS004G036082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS004G036082PE.getD 8 dflt).g.lo = N3.frac (6332153243) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS004G036082PE.getD 8 dflt).g.hi = q11EdgeS004G036082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS004G036082PE.getD 8 dflt).g.hi = N3.frac (1583038311) (68719476736) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS004G036082PE.getD 8 dflt).l.lo = q11EdgeS004G036082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS004G036082PE.getD 8 dflt).l.lo = N3.frac (246114275567) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS004G036082PE.getD 8 dflt).l.hi = q11EdgeS004G036082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS004G036082PE.getD 8 dflt).l.hi = N3.frac (123057137785) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS004G036082PE.getD 8 dflt).a.lo = q11EdgeS004G036082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS004G036082PE.getD 8 dflt).a.lo = N3.frac (473405120023) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS004G036082PE.getD 8 dflt).a.hi = q11EdgeS004G036082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS004G036082PE.getD 8 dflt).a.hi = N3.frac (473405120025) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt428 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt429 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt430 : (-5927157525000 : Int) * (123057137785 : Int) * (717937835083890801246208 : Int) = (-91172380028415572765625 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge431 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) = N3.frac (-91172380028415572765625) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt433 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt434 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt435 : (-5927157525000 : Int) * (246114275567 : Int) * (1435875670167781602492416 : Int) = (-182344760054608461459375 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge436 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) = N3.frac (-182344760054608461459375) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt438 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt439 : (4930045219460194343321600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt440 : (550907423645469 : Int) * (473405120023 : Int) * (4930045219460194343321600 : Int) = (1119323583744398970579939 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge441 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo) = N3.frac (1119323583744398970579939) (4930045219460194343321600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt443 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt444 : (45948021445369011279757312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt445 : (550907423645469 : Int) * (473405120025 : Int) * (45948021445369011279757312 : Int) = (10432095800541870999696669 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge446 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi) = N3.frac (10432095800541870999696669) (45948021445369011279757312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt448 : (4930045219460194343321600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt449 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt450 : ((-91172380028415572765625 : Int) * 4930045219460194343321600 + (1119323583744398970579939 : Int) * 717937835083890801246208) * (1148700536134225281993932800 : Int) = (114926586966980043720125787 : Int) * 717937835083890801246208 * 4930045219460194343321600 := rfl
  have hBridge451 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo)) = N3.frac (114926586966980043720125787) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt453 : (45948021445369011279757312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt454 : (45948021445369011279757312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt455 : ((-182344760054608461459375 : Int) * 45948021445369011279757312 + (10432095800541870999696669 : Int) * 1435875670167781602492416) * (45948021445369011279757312 : Int) = (4597063478794400232996669 : Int) * 1435875670167781602492416 * 45948021445369011279757312 := rfl
  have hBridge456 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi)) = N3.frac (4597063478794400232996669) (45948021445369011279757312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS004G036082F00.g.lo = N3.frac (505201580275) (549755813888) := rfl
  have hBridge458 : q11EdgeS004G036082F00.g.hi = N3.frac (1010403160631) (1099511627776) := rfl
  have hBridge459 : q11EdgeS004G036082F00.l.lo = N3.frac (1960340664075) (2199023255552) := rfl
  have hBridge460 : q11EdgeS004G036082F00.l.hi = N3.frac (1960340664145) (2199023255552) := rfl
  have hBridge461 : q11EdgeS004G036082F00.a.lo = N3.frac (313613184793) (274877906944) := rfl
  have hBridge462 : q11EdgeS004G036082F00.a.hi = N3.frac (627226369587) (549755813888) := rfl
  have hBridge463 : (q11EdgeS004G036082FE.getD 0 dflt).g.lo = q11EdgeS004G036082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS004G036082FE.getD 0 dflt).g.lo = N3.frac (505201580275) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS004G036082FE.getD 0 dflt).g.hi = q11EdgeS004G036082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS004G036082FE.getD 0 dflt).g.hi = N3.frac (1010403160631) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS004G036082FE.getD 0 dflt).l.lo = q11EdgeS004G036082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS004G036082FE.getD 0 dflt).l.lo = N3.frac (1960340664075) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS004G036082FE.getD 0 dflt).l.hi = q11EdgeS004G036082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS004G036082FE.getD 0 dflt).l.hi = N3.frac (1960340664145) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS004G036082FE.getD 0 dflt).a.lo = q11EdgeS004G036082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS004G036082FE.getD 0 dflt).a.lo = N3.frac (313613184793) (274877906944) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS004G036082FE.getD 0 dflt).a.hi = q11EdgeS004G036082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS004G036082FE.getD 0 dflt).a.hi = N3.frac (627226369587) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt476 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt477 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt478 : (-5927157525000 : Int) * (1960340664145 : Int) * (1435875670167781602492416 : Int) = (-1452405989881316805140625 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge479 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) = N3.frac (-1452405989881316805140625) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt481 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt482 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt483 : (-5927157525000 : Int) * (1960340664075 : Int) * (1435875670167781602492416 : Int) = (-1452405989829454176796875 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge484 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) = N3.frac (-1452405989829454176796875) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt486 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt487 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt488 : (550907423645469 : Int) * (313613184793 : Int) * (287175134033556320498483200 : Int) = (172771831655562007214152917 : Int) * 1044737051537800 * 274877906944 := rfl
  have hBridge489 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo) = N3.frac (172771831655562007214152917) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt491 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt492 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt493 : (550907423645469 : Int) * (627226369587 : Int) * (574350268067112640996966400 : Int) = (345543663311674921851951303 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge494 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi) = N3.frac (345543663311674921851951303) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt496 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt497 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt498 : ((-1452405989881316805140625 : Int) * 287175134033556320498483200 + (172771831655562007214152917 : Int) * 1435875670167781602492416) * (287175134033556320498483200 : Int) = (-117709366320701353813972083 : Int) * 1435875670167781602492416 * 287175134033556320498483200 := rfl
  have hBridge499 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) = N3.frac (-117709366320701353813972083) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt501 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt502 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt503 : ((-1452405989829454176796875 : Int) * 574350268067112640996966400 + (345543663311674921851951303 : Int) * 1435875670167781602492416) * (574350268067112640996966400 : Int) = (-235418732620106748866798697 : Int) * 1435875670167781602492416 * 574350268067112640996966400 := rfl
  have hBridge504 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) = N3.frac (-235418732620106748866798697) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS004G036082F01.g.lo = N3.frac (1088606069871) (549755813888) := rfl
  have hBridge506 : q11EdgeS004G036082F01.g.hi = N3.frac (2177212140401) (1099511627776) := rfl
  have hBridge507 : q11EdgeS004G036082F01.l.lo = N3.frac (1336966738361) (1099511627776) := rfl
  have hBridge508 : q11EdgeS004G036082F01.l.hi = N3.frac (1336966738565) (1099511627776) := rfl
  have hBridge509 : q11EdgeS004G036082F01.a.lo = N3.frac (1390631798445) (1099511627776) := rfl
  have hBridge510 : q11EdgeS004G036082F01.a.hi = N3.frac (1390631798447) (1099511627776) := rfl
  have hBridge511 : (q11EdgeS004G036082FE.getD 1 dflt).g.lo = q11EdgeS004G036082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS004G036082FE.getD 1 dflt).g.lo = N3.frac (1088606069871) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS004G036082FE.getD 1 dflt).g.hi = q11EdgeS004G036082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS004G036082FE.getD 1 dflt).g.hi = N3.frac (2177212140401) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS004G036082FE.getD 1 dflt).l.lo = q11EdgeS004G036082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS004G036082FE.getD 1 dflt).l.lo = N3.frac (1336966738361) (1099511627776) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS004G036082FE.getD 1 dflt).l.hi = q11EdgeS004G036082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS004G036082FE.getD 1 dflt).l.hi = N3.frac (1336966738565) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS004G036082FE.getD 1 dflt).a.lo = q11EdgeS004G036082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS004G036082FE.getD 1 dflt).a.lo = N3.frac (1390631798445) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS004G036082FE.getD 1 dflt).a.hi = q11EdgeS004G036082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS004G036082FE.getD 1 dflt).a.hi = N3.frac (1390631798447) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt524 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt525 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt526 : (-5927157525000 : Int) * (1336966738565 : Int) * (717937835083890801246208 : Int) = (-990551558145030931453125 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge527 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) = N3.frac (-990551558145030931453125) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt529 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt530 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt531 : (-5927157525000 : Int) * (1336966738361 : Int) * (717937835083890801246208 : Int) = (-990551557993888414565625 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge532 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) = N3.frac (-990551557993888414565625) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt534 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt535 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt536 : (550907423645469 : Int) * (1390631798445 : Int) * (229740107226845056398786560 : Int) = (153221876264160014709099141 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge537 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo) = N3.frac (153221876264160014709099141) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt539 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt540 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt541 : (550907423645469 : Int) * (1390631798447 : Int) * (1148700536134225281993932800 : Int) = (766109381321901888392786643 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge542 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi) = N3.frac (766109381321901888392786643) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt544 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt545 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt546 : ((-990551558145030931453125 : Int) * 229740107226845056398786560 + (153221876264160014709099141 : Int) * 717937835083890801246208) * (229740107226845056398786560 : Int) = (-163754622342249883355900859 : Int) * 717937835083890801246208 * 229740107226845056398786560 := rfl
  have hBridge547 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) = N3.frac (-163754622342249883355900859) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt549 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt550 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt551 : ((-990551557993888414565625 : Int) * 1148700536134225281993932800 + (766109381321901888392786643 : Int) * 717937835083890801246208) * (1148700536134225281993932800 : Int) = (-818773111468319574912213357 : Int) * 717937835083890801246208 * 1148700536134225281993932800 := rfl
  have hBridge552 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) = N3.frac (-818773111468319574912213357) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS004G036082F02.g.lo = N3.frac (3657701168553) (1099511627776) := rfl
  have hBridge554 : q11EdgeS004G036082F02.g.hi = N3.frac (228606323035) (68719476736) := rfl
  have hBridge555 : q11EdgeS004G036082F02.l.lo = N3.frac (806663194301) (549755813888) := rfl
  have hBridge556 : q11EdgeS004G036082F02.l.hi = N3.frac (1613326388603) (1099511627776) := rfl
  have hBridge557 : q11EdgeS004G036082F02.a.lo = N3.frac (1467061092595) (1099511627776) := rfl
  have hBridge558 : q11EdgeS004G036082F02.a.hi = N3.frac (1467061092597) (1099511627776) := rfl
  have hBridge559 : (q11EdgeS004G036082FE.getD 2 dflt).g.lo = q11EdgeS004G036082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS004G036082FE.getD 2 dflt).g.lo = N3.frac (3657701168553) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS004G036082FE.getD 2 dflt).g.hi = q11EdgeS004G036082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS004G036082FE.getD 2 dflt).g.hi = N3.frac (228606323035) (68719476736) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS004G036082FE.getD 2 dflt).l.lo = q11EdgeS004G036082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS004G036082FE.getD 2 dflt).l.lo = N3.frac (806663194301) (549755813888) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS004G036082FE.getD 2 dflt).l.hi = q11EdgeS004G036082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS004G036082FE.getD 2 dflt).l.hi = N3.frac (1613326388603) (1099511627776) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS004G036082FE.getD 2 dflt).a.lo = q11EdgeS004G036082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS004G036082FE.getD 2 dflt).a.lo = N3.frac (1467061092595) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS004G036082FE.getD 2 dflt).a.hi = q11EdgeS004G036082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS004G036082FE.getD 2 dflt).a.hi = N3.frac (1467061092597) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt572 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt573 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt574 : (-5927157525000 : Int) * (1613326388603 : Int) * (717937835083890801246208 : Int) = (-1195304955561168210946875 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge575 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) = N3.frac (-1195304955561168210946875) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt577 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt578 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt579 : (-5927157525000 : Int) * (806663194301 : Int) * (358968917541945400623104 : Int) = (-597652477780213658128125 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge580 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) = N3.frac (-597652477780213658128125) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt582 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt583 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt584 : (550907423645469 : Int) * (1467061092595 : Int) * (229740107226845056398786560 : Int) = (161642969370403657812240411 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge585 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo) = N3.frac (161642969370403657812240411) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt587 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt588 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt589 : (550907423645469 : Int) * (1467061092597 : Int) * (1148700536134225281993932800 : Int) = (808214846853120103908492993 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge590 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi) = N3.frac (808214846853120103908492993) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt592 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt593 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt594 : ((-1195304955561168210946875 : Int) * 229740107226845056398786560 + (161642969370403657812240411 : Int) * 717937835083890801246208) * (229740107226845056398786560 : Int) = (-220854616409170169690759589 : Int) * 717937835083890801246208 * 229740107226845056398786560 := rfl
  have hBridge595 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) = N3.frac (-220854616409170169690759589) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt597 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt598 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt599 : ((-597652477780213658128125 : Int) * 1148700536134225281993932800 + (808214846853120103908492993 : Int) * 358968917541945400623104) * (1148700536134225281993932800 : Int) = (-1104273082043563602101507007 : Int) * 358968917541945400623104 * 1148700536134225281993932800 := rfl
  have hBridge600 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) = N3.frac (-1104273082043563602101507007) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS004G036082F03.g.lo = N3.frac (5386341194443) (1099511627776) := rfl
  have hBridge602 : q11EdgeS004G036082F03.g.hi = N3.frac (5386341194451) (1099511627776) := rfl
  have hBridge603 : q11EdgeS004G036082F03.l.lo = N3.frac (1836747281371) (1099511627776) := rfl
  have hBridge604 : q11EdgeS004G036082F03.l.hi = N3.frac (459186820343) (274877906944) := rfl
  have hBridge605 : q11EdgeS004G036082F03.a.lo = N3.frac (757775047339) (549755813888) := rfl
  have hBridge606 : q11EdgeS004G036082F03.a.hi = N3.frac (189443761835) (137438953472) := rfl
  have hBridge607 : (q11EdgeS004G036082FE.getD 3 dflt).g.lo = q11EdgeS004G036082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS004G036082FE.getD 3 dflt).g.lo = N3.frac (5386341194443) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS004G036082FE.getD 3 dflt).g.hi = q11EdgeS004G036082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS004G036082FE.getD 3 dflt).g.hi = N3.frac (5386341194451) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS004G036082FE.getD 3 dflt).l.lo = q11EdgeS004G036082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS004G036082FE.getD 3 dflt).l.lo = N3.frac (1836747281371) (1099511627776) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS004G036082FE.getD 3 dflt).l.hi = q11EdgeS004G036082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS004G036082FE.getD 3 dflt).l.hi = N3.frac (459186820343) (274877906944) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS004G036082FE.getD 3 dflt).a.lo = q11EdgeS004G036082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS004G036082FE.getD 3 dflt).a.lo = N3.frac (757775047339) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS004G036082FE.getD 3 dflt).a.hi = q11EdgeS004G036082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS004G036082FE.getD 3 dflt).a.hi = N3.frac (189443761835) (137438953472) := hBridge617.trans hBridge606
  have hInt619 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt620 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt621 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt622 : (-5927157525000 : Int) * (459186820343 : Int) * (179484458770972700311552 : Int) = (-340209077197104441384375 : Int) * 5223685257689 * 274877906944 := rfl
  have hBridge623 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) = N3.frac (-340209077197104441384375) (179484458770972700311552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt625 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt626 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt627 : (-5927157525000 : Int) * (1836747281371 : Int) * (717937835083890801246208 : Int) = (-1360836308787676870846875 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge628 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) = N3.frac (-1360836308787676870846875) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt630 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt631 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt632 : (550907423645469 : Int) * (757775047339 : Int) * (574350268067112640996966400 : Int) = (417463899032351799427856991 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge633 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo) = N3.frac (417463899032351799427856991) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt635 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt636 : (28717513403355632049848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt637 : (550907423645469 : Int) * (189443761835 : Int) * (28717513403355632049848320 : Int) = (20873194951645135342575123 : Int) * 1044737051537800 * 137438953472 := rfl
  have hBridge638 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi) = N3.frac (20873194951645135342575123) (28717513403355632049848320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (179484458770972700311552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt640 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt641 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt642 : ((-340209077197104441384375 : Int) * 574350268067112640996966400 + (417463899032351799427856991 : Int) * 179484458770972700311552) * (574350268067112640996966400 : Int) = (-671205147998382413002143009 : Int) * 179484458770972700311552 * 574350268067112640996966400 := rfl
  have hBridge643 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)) = N3.frac (-671205147998382413002143009) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt645 : (28717513403355632049848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt646 : (28717513403355632049848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt647 : ((-1360836308787676870846875 : Int) * 28717513403355632049848320 + (20873194951645135342575123 : Int) * 717937835083890801246208) * (28717513403355632049848320 : Int) = (-33560257399861939491299877 : Int) * 717937835083890801246208 * 28717513403355632049848320 := rfl
  have hBridge648 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)) = N3.frac (-33560257399861939491299877) (28717513403355632049848320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS004G036082F04.g.lo = N3.frac (457441889641) (68719476736) := rfl
  have hBridge650 : q11EdgeS004G036082F04.g.hi = N3.frac (7319070234269) (1099511627776) := rfl
  have hBridge651 : q11EdgeS004G036082F04.l.lo = N3.frac (1011795003761) (549755813888) := rfl
  have hBridge652 : q11EdgeS004G036082F04.l.hi = N3.frac (4047180015047) (2199023255552) := rfl
  have hBridge653 : q11EdgeS004G036082F04.a.lo = N3.frac (1548932664403) (1099511627776) := rfl
  have hBridge654 : q11EdgeS004G036082F04.a.hi = N3.frac (1548932664405) (1099511627776) := rfl
  have hBridge655 : (q11EdgeS004G036082FE.getD 4 dflt).g.lo = q11EdgeS004G036082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS004G036082FE.getD 4 dflt).g.lo = N3.frac (457441889641) (68719476736) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS004G036082FE.getD 4 dflt).g.hi = q11EdgeS004G036082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS004G036082FE.getD 4 dflt).g.hi = N3.frac (7319070234269) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS004G036082FE.getD 4 dflt).l.lo = q11EdgeS004G036082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS004G036082FE.getD 4 dflt).l.lo = N3.frac (1011795003761) (549755813888) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS004G036082FE.getD 4 dflt).l.hi = q11EdgeS004G036082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS004G036082FE.getD 4 dflt).l.hi = N3.frac (4047180015047) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS004G036082FE.getD 4 dflt).a.lo = q11EdgeS004G036082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS004G036082FE.getD 4 dflt).a.lo = N3.frac (1548932664403) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS004G036082FE.getD 4 dflt).a.hi = q11EdgeS004G036082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS004G036082FE.getD 4 dflt).a.hi = N3.frac (1548932664405) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt668 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt669 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt670 : (-5927157525000 : Int) * (4047180015047 : Int) * (1435875670167781602492416 : Int) = (-2998534185151929909834375 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge671 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.hi) = N3.frac (-2998534185151929909834375) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt673 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt674 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt675 : (-5927157525000 : Int) * (1011795003761 : Int) * (358968917541945400623104 : Int) = (-749633546287426806440625 : Int) * 5223685257689 * 549755813888 := rfl
  have hBridge676 : (q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.lo) = N3.frac (-749633546287426806440625) (358968917541945400623104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt678 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt679 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt680 : (550907423645469 : Int) * (1548932664403 : Int) * (1148700536134225281993932800 : Int) = (853318503546568581428540007 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge681 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.lo) = N3.frac (853318503546568581428540007) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt683 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt684 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt685 : (550907423645469 : Int) * (1548932664405 : Int) * (229740107226845056398786560 : Int) = (170663700709534079255166189 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge686 : (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.hi) = N3.frac (170663700709534079255166189) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt688 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt689 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt690 : ((-2998534185151929909834375 : Int) * 1148700536134225281993932800 + (853318503546568581428540007 : Int) * 1435875670167781602492416) * (1148700536134225281993932800 : Int) = (-1545508844574975346438959993 : Int) * 1435875670167781602492416 * 1148700536134225281993932800 := rfl
  have hBridge691 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.lo)) = N3.frac (-1545508844574975346438959993) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (358968917541945400623104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt693 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt694 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt695 : ((-749633546287426806440625 : Int) * 229740107226845056398786560 + (170663700709534079255166189 : Int) * 358968917541945400623104) * (229740107226845056398786560 : Int) = (-309101768914419076866833811 : Int) * 358968917541945400623104 * 229740107226845056398786560 := rfl
  have hBridge696 : ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.hi)) = N3.frac (-309101768914419076866833811) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS004G036082E0.g.lo = N3.frac (574159543155) (1099511627776) := rfl
  have hBridge698 : q11EdgeS004G036082E0.g.hi = N3.frac (71769942895) (137438953472) := rfl
  have hBridge699 : q11EdgeS004G036082E0.l.lo = N3.frac (759421162327) (1099511627776) := rfl
  have hBridge700 : q11EdgeS004G036082E0.l.hi = N3.frac (94927645291) (137438953472) := rfl
  have hBridge701 : q11EdgeS004G036082E0.a.lo = N3.frac (284850718767) (274877906944) := rfl
  have hBridge702 : q11EdgeS004G036082E0.a.hi = N3.frac (569701437535) (549755813888) := rfl
  have hInt703 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt704 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt705 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt706 : (-5927157525000 : Int) * (94927645291 : Int) * (89742229385486350155776 : Int) = (-70331388389635183096875 : Int) * 5223685257689 * 137438953472 := rfl
  have hBridge707 : (q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) = N3.frac (-70331388389635183096875) (89742229385486350155776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt709 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt710 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt711 : (-5927157525000 : Int) * (759421162327 : Int) * (717937835083890801246208 : Int) = (-562651107116340570084375 : Int) * 5223685257689 * 1099511627776 := rfl
  have hBridge712 : (q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) = N3.frac (-562651107116340570084375) (717937835083890801246208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt714 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt715 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt716 : (550907423645469 : Int) * (284850718767 : Int) * (287175134033556320498483200 : Int) = (156926375599488016032816723 : Int) * 1044737051537800 * 274877906944 := rfl
  have hBridge717 : (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo) = N3.frac (156926375599488016032816723) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt719 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt720 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt721 : (550907423645469 : Int) * (569701437535 : Int) * (114870053613422528199393280 : Int) = (62770550239905387897855783 : Int) * 1044737051537800 * 549755813888 := rfl
  have hBridge722 : (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi) = N3.frac (62770550239905387897855783) (114870053613422528199393280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (89742229385486350155776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt724 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt725 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt726 : ((-70331388389635183096875 : Int) * 287175134033556320498483200 + (156926375599488016032816723 : Int) * 89742229385486350155776) * (287175134033556320498483200 : Int) = (-68134067247344569877183277 : Int) * 89742229385486350155776 * 287175134033556320498483200 := rfl
  have hBridge727 : ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)) = N3.frac (-68134067247344569877183277) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (717937835083890801246208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt729 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt730 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt731 : ((-562651107116340570084375 : Int) * 114870053613422528199393280 + (62770550239905387897855783 : Int) * 717937835083890801246208) * (114870053613422528199393280 : Int) = (-27253626898709103315644217 : Int) * 717937835083890801246208 * 114870053613422528199393280 := rfl
  have hBridge732 : ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)) = N3.frac (-27253626898709103315644217) (114870053613422528199393280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS004G036082E2.g.lo = N3.frac (-8987617971) (1099511627776) := rfl
  have hBridge734 : q11EdgeS004G036082E2.g.hi = N3.frac (-561726123) (68719476736) := rfl
  have hBridge735 : q11EdgeS004G036082E2.l.lo = N3.frac (117871188979) (2199023255552) := rfl
  have hBridge736 : q11EdgeS004G036082E2.l.hi = N3.frac (117871188981) (2199023255552) := rfl
  have hBridge737 : q11EdgeS004G036082E2.a.lo = N3.frac (-298787459743) (1099511627776) := rfl
  have hBridge738 : q11EdgeS004G036082E2.a.hi = N3.frac (-298787459741) (1099511627776) := rfl
  have hInt739 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt740 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt741 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt742 : (-5927157525000 : Int) * (117871188981 : Int) * (1435875670167781602492416 : Int) = (-87330138093678904003125 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge743 : (q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) = N3.frac (-87330138093678904003125) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt745 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt746 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt747 : (-5927157525000 : Int) * (117871188979 : Int) * (1435875670167781602492416 : Int) = (-87330138092197114621875 : Int) * 5223685257689 * 2199023255552 := rfl
  have hBridge748 : (q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) = N3.frac (-87330138092197114621875) (1435875670167781602492416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt750 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt751 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt752 : (550907423645469 : Int) * (-298787459743 : Int) * (1148700536134225281993932800 : Int) = (-164604229664590415141854467 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge753 : (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo) = N3.frac (-164604229664590415141854467) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (1044737051537800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt755 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt756 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt757 : (550907423645469 : Int) * (-298787459741 : Int) * (1148700536134225281993932800 : Int) = (-164604229663488600294563529 : Int) * 1044737051537800 * 1099511627776 := rfl
  have hBridge758 : (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi) = N3.frac (-164604229663488600294563529) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt760 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt761 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt762 : ((-87330138093678904003125 : Int) * 1148700536134225281993932800 + (-164604229664590415141854467 : Int) * 1435875670167781602492416) * (1148700536134225281993932800 : Int) = (-234468340139533538344354467 : Int) * 1435875670167781602492416 * 1148700536134225281993932800 := rfl
  have hBridge763 : ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo)) = N3.frac (-234468340139533538344354467) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (1435875670167781602492416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt765 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt766 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt767 : ((-87330138092197114621875 : Int) * 1148700536134225281993932800 + (-164604229663488600294563529 : Int) * 1435875670167781602492416) * (1148700536134225281993932800 : Int) = (-234468340137246291992063529 : Int) * 1435875670167781602492416 * 1148700536134225281993932800 := rfl
  have hBridge768 : ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi)) = N3.frac (-234468340137246291992063529) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt796 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt797 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt798 : ((-10650989178869114298893601 : Int) * 1148700536134225281993932800 - (-119917131293168768296444767 : Int) * 71793783508389080124620800) * (1148700536134225281993932800 : Int) = (-50498695568737060485852849 : Int) * 71793783508389080124620800 * 1148700536134225281993932800 := rfl
  have hBridge799 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))) = N3.frac (-50498695568737060485852849) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt801 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt802 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt803 : ((-85207913428920217586253339 : Int) * 229740107226845056398786560 - (-23983426315280656266747141 : Int) * 574350268067112640996966400) * (1148700536134225281993932800 : Int) = (-50498695281437153838770973 : Int) * 574350268067112640996966400 * 229740107226845056398786560 := rfl
  have hBridge804 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))) = N3.frac (-50498695281437153838770973) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt806 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7 rfl
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt810 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt811 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt812 : (7 : Int) * (-50498695568737060485852849 : Int) * (35896891754194540062310400000000000000 : Int) = (-117830289660386474466989981 : Int) * 93750000000 * 1148700536134225281993932800 := rfl
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)))) = N3.frac (-117830289660386474466989981) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt815 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt816 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt817 : (7 : Int) * (-50498695281437153838770973 : Int) * (35896891754194540062310400000000000000 : Int) = (-117830288990020025623798937 : Int) * 93750000000 * 1148700536134225281993932800 := rfl
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)))) = N3.frac (-117830288990020025623798937) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt820 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt821 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt822 : ((0 : Int) * 35896891754194540062310400000000000000 + (-117830289660386474466989981 : Int) * 1) * (35896891754194540062310400000000000000 : Int) = (-117830289660386474466989981 : Int) * 1 * 35896891754194540062310400000000000000 := rfl
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) = N3.frac (-117830289660386474466989981) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt825 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt826 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt827 : ((0 : Int) * 35896891754194540062310400000000000000 + (-117830288990020025623798937 : Int) * 1) * (35896891754194540062310400000000000000 : Int) = (-117830288990020025623798937 : Int) * 1 * 35896891754194540062310400000000000000 := rfl
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) = N3.frac (-117830288990020025623798937) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt847 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt848 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt849 : ((-23983426315280656266747141 : Int) * 287175134033556320498483200 - (-17677179995087087845440639 : Int) * 229740107226845056398786560) * (1148700536134225281993932800 : Int) = (-49208411596054929951973149 : Int) * 229740107226845056398786560 * 287175134033556320498483200 := rfl
  have hBridge850 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))) = N3.frac (-49208411596054929951973149) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt852 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt853 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt854 : ((-119917131293168768296444767 : Int) * 574350268067112640996966400 - (-35354359991910514619526747 : Int) * 1148700536134225281993932800) * (1148700536134225281993932800 : Int) = (-49208411309347739057391273 : Int) * 1148700536134225281993932800 * 574350268067112640996966400 := rfl
  have hBridge855 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))) = N3.frac (-49208411309347739057391273) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt857 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt861 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt862 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt863 : (0 : Int) * (-49208411596054929951973149 : Int) * (1 : Int) = (0 : Int) * 1 * 1148700536134225281993932800 := rfl
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt866 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt867 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt868 : (0 : Int) * (-49208411309347739057391273 : Int) * (1 : Int) = (0 : Int) * 1 * 1148700536134225281993932800 := rfl
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt871 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt872 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt873 : ((-117830289660386474466989981 : Int) * 1 + (0 : Int) * 35896891754194540062310400000000000000) * (35896891754194540062310400000000000000 : Int) = (-117830289660386474466989981 : Int) * 35896891754194540062310400000000000000 * 1 := rfl
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) = N3.frac (-117830289660386474466989981) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt876 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt877 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt878 : ((-117830288990020025623798937 : Int) * 1 + (0 : Int) * 35896891754194540062310400000000000000) * (35896891754194540062310400000000000000 : Int) = (-117830288990020025623798937 : Int) * 35896891754194540062310400000000000000 * 1 := rfl
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) = N3.frac (-117830288990020025623798937) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt898 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt899 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt900 : ((-35354359991910514619526747 : Int) * 114870053613422528199393280 - (-2379019989371769515438229 : Int) * 574350268067112640996966400) * (287175134033556320498483200 : Int) = (-11729630022525833521167801 : Int) * 574350268067112640996966400 * 114870053613422528199393280 := rfl
  have hBridge901 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))) = N3.frac (-11729630022525833521167801) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt903 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt904 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt905 : ((-17677179995087087845440639 : Int) * 287175134033556320498483200 - (-5947549974001235376668307 : Int) * 287175134033556320498483200) * (71793783508389080124620800 : Int) = (-2932407505271463117193083 : Int) * 287175134033556320498483200 * 287175134033556320498483200 := rfl
  have hBridge906 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))) = N3.frac (-2932407505271463117193083) (71793783508389080124620800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt908 : 0 < (15000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14999999999 rfl
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308106253 rfl
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt912 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt913 : (1435875670167781602492416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt914 : (4308106253 : Int) * (-11729630022525833521167801 : Int) * (1435875670167781602492416000000000000 : Int) = (-16844164148473358082193337116786551 : Int) * 15000000000 * 287175134033556320498483200 := rfl
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)))) = N3.frac (-16844164148473358082193337116786551) (1435875670167781602492416000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt917 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt918 : (358968917541945400623104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt919 : (4308106253 : Int) * (-2932407505271463117193083 : Int) * (358968917541945400623104000000000000 : Int) = (-4211041036601373572546130893549333 : Int) * 15000000000 * 71793783508389080124620800 := rfl
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)))) = N3.frac (-4211041036601373572546130893549333) (358968917541945400623104000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt922 : (1435875670167781602492416000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt923 : (92517762253078711500800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt924 : ((-117830289660386474466989981 : Int) * 1435875670167781602492416000000000000 + (-16844164148473358082193337116786551 : Int) * 35896891754194540062310400000000000000) * (92517762253078711500800000000000000 : Int) = (-1085319855231093406482525521615087 : Int) * 35896891754194540062310400000000000000 * 1435875670167781602492416000000000000 := rfl
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) = N3.frac (-1085319855231093406482525521615087) (92517762253078711500800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt927 : (358968917541945400623104000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt928 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt929 : ((-117830288990020025623798937 : Int) * 358968917541945400623104000000000000 + (-4211041036601373572546130893549333 : Int) * 35896891754194540062310400000000000000) * (35896891754194540062310400000000000000 : Int) = (-421104103777967646244633114978732237 : Int) * 35896891754194540062310400000000000000 * 358968917541945400623104000000000000 := rfl
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) = N3.frac (-421104103777967646244633114978732237) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt949 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt950 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt951 : ((-5947549974001235376668307 : Int) * 1148700536134225281993932800 - (19506004152708982372002333 : Int) * 287175134033556320498483200) * (1148700536134225281993932800 : Int) = (-43296204048713923878675561 : Int) * 287175134033556320498483200 * 1148700536134225281993932800 := rfl
  have hBridge952 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))) = N3.frac (-43296204048713923878675561) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt954 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt955 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt956 : ((-2379019989371769515438229 : Int) * 229740107226845056398786560 - (3901200830084347203942279 : Int) * 114870053613422528199393280) * (229740107226845056398786560 : Int) = (-8659240808827886234818737 : Int) * 114870053613422528199393280 * 229740107226845056398786560 := rfl
  have hBridge957 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))) = N3.frac (-8659240808827886234818737) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt959 : 0 < (375000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374999999999 rfl
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206939134529 rfl
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt963 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt964 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt965 : (206939134529 : Int) * (-43296204048713923878675561 : Int) * (143587567016778160249241600000000000000 : Int) = (-2986559664743948387654902464041181923 : Int) * 375000000000 * 1148700536134225281993932800 := rfl
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)))) = N3.frac (-2986559664743948387654902464041181923) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt968 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt969 : (28717513403355632049848320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt970 : (206939134529 : Int) * (-8659240808827886234818737 : Int) * (28717513403355632049848320000000000000 : Int) = (-597311932885680240117953966657623291 : Int) * 375000000000 * 229740107226845056398786560 := rfl
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)))) = N3.frac (-597311932885680240117953966657623291) (28717513403355632049848320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (92517762253078711500800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt973 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt974 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt975 : ((-1085319855231093406482525521615087 : Int) * 143587567016778160249241600000000000000 + (-2986559664743948387654902464041181923 : Int) * 92517762253078711500800000000000000) * (143587567016778160249241600000000000000 : Int) = (-4670976080062605354515782073587796947 : Int) * 92517762253078711500800000000000000 * 143587567016778160249241600000000000000 := rfl
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) = N3.frac (-4670976080062605354515782073587796947) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt978 : (28717513403355632049848320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt979 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt980 : ((-421104103777967646244633114978732237 : Int) * 28717513403355632049848320000000000000 + (-597311932885680240117953966657623291 : Int) * 35896891754194540062310400000000000000) * (143587567016778160249241600000000000000 : Int) = (-4670976079540271785568302293203045403 : Int) * 35896891754194540062310400000000000000 * 28717513403355632049848320000000000000 := rfl
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) = N3.frac (-4670976079540271785568302293203045403) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1000 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1001 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1002 : ((3901200830084347203942279 : Int) * 287175134033556320498483200 - (14360644829222895338795661 : Int) * 229740107226845056398786560) * (1148700536134225281993932800 : Int) = (-37936575166469845335471249 : Int) * 229740107226845056398786560 * 287175134033556320498483200 := rfl
  have hBridge1003 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))) = N3.frac (-37936575166469845335471249) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1005 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1006 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1007 : ((19506004152708982372002333 : Int) * 574350268067112640996966400 - (28721289657005809625195853 : Int) * 1148700536134225281993932800) * (1148700536134225281993932800 : Int) = (-37936575161302636878389373 : Int) * 1148700536134225281993932800 * 574350268067112640996966400 := rfl
  have hBridge1008 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))) = N3.frac (-37936575161302636878389373) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1010 : 0 < (7500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7499999999 rfl
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5217083837 rfl
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1014 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1015 : (2871751340335563204984832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1016 : (5217083837 : Int) * (-37936575166469845335471249 : Int) * (2871751340335563204984832000000000000 : Int) = (-65972764377375138149192298645367471 : Int) * 7500000000 * 1148700536134225281993932800 := rfl
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)))) = N3.frac (-65972764377375138149192298645367471) (2871751340335563204984832000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1019 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1020 : (2871751340335563204984832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1021 : (5217083837 : Int) * (-37936575161302636878389373 : Int) * (2871751340335563204984832000000000000 : Int) = (-65972764368389218241241777490288067 : Int) * 7500000000 * 1148700536134225281993932800 := rfl
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)))) = N3.frac (-65972764368389218241241777490288067) (2871751340335563204984832000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1024 : (2871751340335563204984832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1025 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1026 : ((-4670976080062605354515782073587796947 : Int) * 2871751340335563204984832000000000000 + (-65972764377375138149192298645367471 : Int) * 143587567016778160249241600000000000000) * (143587567016778160249241600000000000000 : Int) = (-7969614298931362261975397005856170497 : Int) * 143587567016778160249241600000000000000 * 2871751340335563204984832000000000000 := rfl
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) = N3.frac (-7969614298931362261975397005856170497) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1029 : (2871751340335563204984832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1030 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1031 : ((-4670976079540271785568302293203045403 : Int) * 2871751340335563204984832000000000000 + (-65972764368389218241241777490288067 : Int) * 143587567016778160249241600000000000000) * (143587567016778160249241600000000000000 : Int) = (-7969614297959732697630391167717448753 : Int) * 143587567016778160249241600000000000000 * 2871751340335563204984832000000000000 := rfl
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) = N3.frac (-7969614297959732697630391167717448753) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1051 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1052 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1053 : ((28721289657005809625195853 : Int) * 287175134033556320498483200 - (21955657655288037250302603 : Int) * 574350268067112640996966400) * (574350268067112640996966400 : Int) = (-15190025653570264875409353 : Int) * 574350268067112640996966400 * 287175134033556320498483200 := rfl
  have hBridge1054 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))) = N3.frac (-15190025653570264875409353) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1056 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1057 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1058 : ((14360644829222895338795661 : Int) * 574350268067112640996966400 - (43911315306172514685709737 : Int) * 287175134033556320498483200) * (114870053613422528199393280 : Int) = (-3038005129545344801623683 : Int) * 287175134033556320498483200 * 574350268067112640996966400 := rfl
  have hBridge1059 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))) = N3.frac (-3038005129545344801623683) (114870053613422528199393280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1061 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80414701531 rfl
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1065 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1066 : (17948445877097270031155200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1067 : (80414701531 : Int) * (-15190025653570264875409353 : Int) * (17948445877097270031155200000000000000 : Int) = (-407167126393362018164218674313606481 : Int) * 93750000000 * 574350268067112640996966400 := rfl
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)))) = N3.frac (-407167126393362018164218674313606481) (17948445877097270031155200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1070 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1071 : (3589689175419454006231040000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1072 : (80414701531 : Int) * (-3038005129545344801623683 : Int) * (3589689175419454006231040000000000000 : Int) = (-81433425247345297317683624208652891 : Int) * 93750000000 * 114870053613422528199393280 := rfl
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)))) = N3.frac (-81433425247345297317683624208652891) (3589689175419454006231040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1075 : (17948445877097270031155200000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1076 : (28717513403355632049848320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1077 : ((-7969614298931362261975397005856170497 : Int) * 17948445877097270031155200000000000000 + (-407167126393362018164218674313606481 : Int) * 143587567016778160249241600000000000000) * (28717513403355632049848320000000000000 : Int) = (-2245390262015651681457829280073004469 : Int) * 143587567016778160249241600000000000000 * 17948445877097270031155200000000000000 := rfl
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))))) = N3.frac (-2245390262015651681457829280073004469) (28717513403355632049848320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1080 : (3589689175419454006231040000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1081 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1082 : ((-7969614297959732697630391167717448753 : Int) * 3589689175419454006231040000000000000 + (-81433425247345297317683624208652891 : Int) * 143587567016778160249241600000000000000) * (143587567016778160249241600000000000000 : Int) = (-11226951307853544590337736136063564393 : Int) * 143587567016778160249241600000000000000 * 3589689175419454006231040000000000000 := rfl
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))))) = N3.frac (-11226951307853544590337736136063564393) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1102 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1103 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1104 : ((43911315306172514685709737 : Int) * 574350268067112640996966400 - (53994070381132223019739953 : Int) * 574350268067112640996966400) * (71793783508389080124620800 : Int) = (-1260344384369963541753777 : Int) * 574350268067112640996966400 * 574350268067112640996966400 := rfl
  have hBridge1105 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi))) = N3.frac (-1260344384369963541753777) (71793783508389080124620800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1107 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1108 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1109 : ((21955657655288037250302603 : Int) * 143587567016778160249241600 - (13498517512091034079961121 : Int) * 287175134033556320498483200) * (287175134033556320498483200 : Int) = (-5041377368894030909619639 : Int) * 287175134033556320498483200 * 143587567016778160249241600 := rfl
  have hBridge1110 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo))) = N3.frac (-5041377368894030909619639) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1112 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1116 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1117 : (2243555734637158753894400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1118 : (93749999999 : Int) * (-1260344384369963541753777 : Int) * (2243555734637158753894400000000000000 : Int) = (-39385762011141245885015543402748741 : Int) * 93750000000 * 71793783508389080124620800 := rfl
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)))) = N3.frac (-39385762011141245885015543402748741) (2243555734637158753894400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1121 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1122 : (8974222938548635015577600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1123 : (93749999999 : Int) * (-5041377368894030909619639 : Int) * (8974222938548635015577600000000000000 : Int) = (-157543042776258006802649041780126787 : Int) * 93750000000 * 287175134033556320498483200 := rfl
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)))) = N3.frac (-157543042776258006802649041780126787) (8974222938548635015577600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (28717513403355632049848320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1126 : (2243555734637158753894400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1127 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1128 : ((-2245390262015651681457829280073004469 : Int) * 2243555734637158753894400000000000000 + (-39385762011141245885015543402748741 : Int) * 28717513403355632049848320000000000000) * (143587567016778160249241600000000000000 : Int) = (-13747640078791298143930141178140941769 : Int) * 28717513403355632049848320000000000000 * 2243555734637158753894400000000000000 := rfl
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi))))) = N3.frac (-13747640078791298143930141178140941769) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1131 : (8974222938548635015577600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1132 : (28717513403355632049848320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1133 : ((-11226951307853544590337736136063564393 : Int) * 8974222938548635015577600000000000000 + (-157543042776258006802649041780126787 : Int) * 143587567016778160249241600000000000000) * (28717513403355632049848320000000000000 : Int) = (-2749527998454734539836024160909118597 : Int) * 143587567016778160249241600000000000000 * 8974222938548635015577600000000000000 := rfl
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo))))) = N3.frac (-2749527998454734539836024160909118597) (28717513403355632049848320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1153 : (45948021445369011279757312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1154 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1155 : ((13498517512091034079961121 : Int) * 45948021445369011279757312 - (4597063478794400232996669 : Int) * 143587567016778160249241600) * (1148700536134225281993932800 : Int) = (-6938446873131733185227757 : Int) * 143587567016778160249241600 * 45948021445369011279757312 := rfl
  have hBridge1156 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))) = N3.frac (-6938446873131733185227757) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1158 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1159 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1160 : ((53994070381132223019739953 : Int) * 1148700536134225281993932800 - (114926586966980043720125787 : Int) * 574350268067112640996966400) * (1148700536134225281993932800 : Int) = (-6938446204715597680645881 : Int) * 574350268067112640996966400 * 1148700536134225281993932800 := rfl
  have hBridge1161 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))) = N3.frac (-6938446204715597680645881) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1163 : 0 < (93750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93749999999 rfl
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93749999999 rfl
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1167 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1168 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1169 : (93749999999 : Int) * (-6938446873131733185227757 : Int) * (35896891754194540062310400000000000000 : Int) = (-216826464783053846413990161854924081 : Int) * 93750000000 * 1148700536134225281993932800 := rfl
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi)))) = N3.frac (-216826464783053846413990161854924081) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1172 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1173 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1174 : (93749999999 : Int) * (-6938446204715597680645881 : Int) * (35896891754194540062310400000000000000 : Int) = (-216826443895049612118611915356451373 : Int) * 93750000000 * 1148700536134225281993932800 := rfl
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo)))) = N3.frac (-216826443895049612118611915356451373) (35896891754194540062310400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1177 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1178 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1179 : ((-13747640078791298143930141178140941769 : Int) * 35896891754194540062310400000000000000 + (-216826464783053846413990161854924081 : Int) * 143587567016778160249241600000000000000) * (143587567016778160249241600000000000000 : Int) = (-14614945937923513529586101825560638093 : Int) * 143587567016778160249241600000000000000 * 35896891754194540062310400000000000000 := rfl
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))))) = N3.frac (-14614945937923513529586101825560638093) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (28717513403355632049848320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1182 : (35896891754194540062310400000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1183 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1184 : ((-2749527998454734539836024160909118597 : Int) * 35896891754194540062310400000000000000 + (-216826443895049612118611915356451373 : Int) * 28717513403355632049848320000000000000) * (143587567016778160249241600000000000000 : Int) = (-14614945767853871147654568465971398477 : Int) * 28717513403355632049848320000000000000 * 35896891754194540062310400000000000000 := rfl
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))))) = N3.frac (-14614945767853871147654568465971398477) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1204 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1205 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1206 : ((-163754622342249883355900859 : Int) * 574350268067112640996966400 - (-235418732620106748866798697 : Int) * 229740107226845056398786560) * (1148700536134225281993932800 : Int) = (-347935646471035919045906901 : Int) * 229740107226845056398786560 * 574350268067112640996966400 := rfl
  have hBridge1207 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi))) = N3.frac (-347935646471035919045906901) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1209 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1210 : (45948021445369011279757312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1211 : ((-818773111468319574912213357 : Int) * 287175134033556320498483200 - (-117709366320701353813972083 : Int) * 1148700536134225281993932800) * (45948021445369011279757312 : Int) = (-13917425847420566386253001 : Int) * 1148700536134225281993932800 * 287175134033556320498483200 := rfl
  have hBridge1212 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo))) = N3.frac (-13917425847420566386253001) (45948021445369011279757312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1214 : 0 < (187500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187499999999 rfl
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145909140791 rfl
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1218 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1219 : (71793783508389080124620800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1220 : (145909140791 : Int) * (-347935646471035919045906901 : Int) * (71793783508389080124620800000000000000 : Int) = (-16922330409049994071895769470095832897 : Int) * 187500000000 * 1148700536134225281993932800 := rfl
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)))) = N3.frac (-16922330409049994071895769470095832897) (71793783508389080124620800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1223 : (45948021445369011279757312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1224 : (2871751340335563204984832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1225 : (145909140791 : Int) * (-13917425847420566386253001 : Int) * (2871751340335563204984832000000000000 : Int) = (-676893215806529968346917069951754597 : Int) * 187500000000 * 45948021445369011279757312 := rfl
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)))) = N3.frac (-676893215806529968346917069951754597) (2871751340335563204984832000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1228 : (71793783508389080124620800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1229 : (71793783508389080124620800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1230 : ((0 : Int) * 71793783508389080124620800000000000000 + (-16922330409049994071895769470095832897 : Int) * 1) * (71793783508389080124620800000000000000 : Int) = (-16922330409049994071895769470095832897 : Int) * 1 * 71793783508389080124620800000000000000 := rfl
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi))))) = N3.frac (-16922330409049994071895769470095832897) (71793783508389080124620800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1233 : (2871751340335563204984832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1234 : (2871751340335563204984832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1235 : ((0 : Int) * 2871751340335563204984832000000000000 + (-676893215806529968346917069951754597 : Int) * 1) * (2871751340335563204984832000000000000 : Int) = (-676893215806529968346917069951754597 : Int) * 1 * 2871751340335563204984832000000000000 := rfl
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo))))) = N3.frac (-676893215806529968346917069951754597) (2871751340335563204984832000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1255 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1256 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1257 : ((-220854616409170169690759589 : Int) * 1148700536134225281993932800 - (-818773111468319574912213357 : Int) * 229740107226845056398786560) * (287175134033556320498483200 : Int) = (-71374992644382818385396147 : Int) * 229740107226845056398786560 * 1148700536134225281993932800 := rfl
  have hBridge1258 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi))) = N3.frac (-71374992644382818385396147) (287175134033556320498483200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1260 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1261 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1262 : ((-1104273082043563602101507007 : Int) * 229740107226845056398786560 - (-163754622342249883355900859 : Int) * 1148700536134225281993932800) * (143587567016778160249241600 : Int) = (-35687496291539273165250339 : Int) * 1148700536134225281993932800 * 229740107226845056398786560 := rfl
  have hBridge1263 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo))) = N3.frac (-35687496291539273165250339) (143587567016778160249241600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1265 : 0 < (300000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299999999999 rfl
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65207867581 rfl
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1269 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1270 : (28717513403355632049848320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1271 : (65207867581 : Int) * (-71374992644382818385396147 : Int) * (28717513403355632049848320000000000000 : Int) = (-1551403689649921281582161392601203469 : Int) * 300000000000 * 287175134033556320498483200 := rfl
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)))) = N3.frac (-1551403689649921281582161392601203469) (28717513403355632049848320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1274 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1275 : (14358756701677816024924160000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1276 : (65207867581 : Int) * (-35687496291539273165250339 : Int) * (14358756701677816024924160000000000000 : Int) = (-775701844158707165073543612075786653 : Int) * 300000000000 * 143587567016778160249241600 := rfl
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)))) = N3.frac (-775701844158707165073543612075786653) (14358756701677816024924160000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (71793783508389080124620800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1279 : (28717513403355632049848320000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1280 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1281 : ((-16922330409049994071895769470095832897 : Int) * 28717513403355632049848320000000000000 + (-1551403689649921281582161392601203469 : Int) * 71793783508389080124620800000000000000) * (143587567016778160249241600000000000000 : Int) = (-41601679266349594551702345903197683139 : Int) * 71793783508389080124620800000000000000 * 28717513403355632049848320000000000000 := rfl
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi))))) = N3.frac (-41601679266349594551702345903197683139) (143587567016778160249241600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (2871751340335563204984832000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1284 : (14358756701677816024924160000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1285 : (7179378350838908012462080000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1286 : ((-676893215806529968346917069951754597 : Int) * 14358756701677816024924160000000000000 + (-775701844158707165073543612075786653 : Int) * 2871751340335563204984832000000000000) * (7179378350838908012462080000000000000 : Int) = (-2080083961595678503404064480917279819 : Int) * 2871751340335563204984832000000000000 * 14358756701677816024924160000000000000 := rfl
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo))))) = N3.frac (-2080083961595678503404064480917279819) (7179378350838908012462080000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1306 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1307 : (4930045219460194343321600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1308 : ((-671205147998382413002143009 : Int) * 1148700536134225281993932800 - (-1104273082043563602101507007 : Int) * 574350268067112640996966400) * (4930045219460194343321600 : Int) = (-1022048128554511690569867 : Int) * 574350268067112640996966400 * 1148700536134225281993932800 := rfl
  have hBridge1309 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi))) = N3.frac (-1022048128554511690569867) (4930045219460194343321600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (28717513403355632049848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1311 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1312 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1313 : ((-33560257399861939491299877 : Int) * 229740107226845056398786560 - (-220854616409170169690759589 : Int) * 28717513403355632049848320) * (229740107226845056398786560 : Int) = (-47627442789725346239639427 : Int) * 28717513403355632049848320 * 229740107226845056398786560 := rfl
  have hBridge1314 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo))) = N3.frac (-47627442789725346239639427) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1316 : 0 < (500000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499999999999 rfl
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2229178589 rfl
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1320 : (4930045219460194343321600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1321 : (2465022609730097171660800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1322 : (2229178589 : Int) * (-1022048128554511690569867 : Int) * (2465022609730097171660800000000000000 : Int) = (-2278327805101236979968540724977663 : Int) * 500000000000 * 4930045219460194343321600 := rfl
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)))) = N3.frac (-2278327805101236979968540724977663) (2465022609730097171660800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1325 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1326 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1327 : (2229178589 : Int) * (-47627442789725346239639427 : Int) * (114870053613422528199393280000000000000 : Int) = (-106170075715678171028015873748628503 : Int) * 500000000000 * 229740107226845056398786560 := rfl
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)))) = N3.frac (-106170075715678171028015873748628503) (114870053613422528199393280000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1330 : (2465022609730097171660800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1331 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1332 : ((-41601679266349594551702345903197683139 : Int) * 2465022609730097171660800000000000000 + (-2278327805101236979968540724977663 : Int) * 143587567016778160249241600000000000000) * (114870053613422528199393280000000000000 : Int) = (-33387513488797393284628410720342105607 : Int) * 143587567016778160249241600000000000000 * 2465022609730097171660800000000000000 := rfl
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi))))) = N3.frac (-33387513488797393284628410720342105607) (114870053613422528199393280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (7179378350838908012462080000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1335 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1336 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1337 : ((-2080083961595678503404064480917279819 : Int) * 114870053613422528199393280000000000000 + (-106170075715678171028015873748628503 : Int) * 7179378350838908012462080000000000000) * (114870053613422528199393280000000000000 : Int) = (-33387513461246534225493047568425105607 : Int) * 7179378350838908012462080000000000000 * 114870053613422528199393280000000000000 := rfl
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo))))) = N3.frac (-33387513461246534225493047568425105607) (114870053613422528199393280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1357 : (28717513403355632049848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1358 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1359 : ((-1545508844574975346438959993 : Int) * 28717513403355632049848320 - (-33560257399861939491299877 : Int) * 1148700536134225281993932800) * (1148700536134225281993932800 : Int) = (-203098548580497766786964913 : Int) * 1148700536134225281993932800 * 28717513403355632049848320 := rfl
  have hBridge1360 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi))) = N3.frac (-203098548580497766786964913) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1362 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1363 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1364 : ((-309101768914419076866833811 : Int) * 574350268067112640996966400 - (-671205147998382413002143009 : Int) * 229740107226845056398786560) * (1148700536134225281993932800 : Int) = (-203098548575330558329883037 : Int) * 229740107226845056398786560 * 574350268067112640996966400 := rfl
  have hBridge1365 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo))) = N3.frac (-203098548575330558329883037) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1367 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1371 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1372 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1373 : (0 : Int) * (-203098548580497766786964913 : Int) * (1 : Int) = (0 : Int) * 1 * 1148700536134225281993932800 := rfl
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1376 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1377 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1378 : (0 : Int) * (-203098548575330558329883037 : Int) * (1 : Int) = (0 : Int) * 1 * 1148700536134225281993932800 := rfl
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1381 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1382 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1383 : ((-33387513488797393284628410720342105607 : Int) * 1 + (0 : Int) * 114870053613422528199393280000000000000) * (114870053613422528199393280000000000000 : Int) = (-33387513488797393284628410720342105607 : Int) * 114870053613422528199393280000000000000 * 1 := rfl
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi))))) = N3.frac (-33387513488797393284628410720342105607) (114870053613422528199393280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1386 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1387 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1388 : ((-33387513461246534225493047568425105607 : Int) * 1 + (0 : Int) * 114870053613422528199393280000000000000) * (114870053613422528199393280000000000000 : Int) = (-33387513461246534225493047568425105607 : Int) * 114870053613422528199393280000000000000 * 1 := rfl
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo))))) = N3.frac (-33387513461246534225493047568425105607) (114870053613422528199393280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (71793783508389080124620800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1391 : (45948021445369011279757312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1392 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1393 : ((-10650989178869114298893601 : Int) * 45948021445369011279757312 - (4597063478794400232996669 : Int) * 71793783508389080124620800) * (1148700536134225281993932800 : Int) = (-285342413831765834607214341 : Int) * 71793783508389080124620800 * 45948021445369011279757312 := rfl
  have hBridge1394 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))) = N3.frac (-285342413831765834607214341) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1396 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1397 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1398 : ((-85207913428920217586253339 : Int) * 1148700536134225281993932800 - (114926586966980043720125787 : Int) * 574350268067112640996966400) * (229740107226845056398786560 : Int) = (-57068482764964095778526493 : Int) * 574350268067112640996966400 * 1148700536134225281993932800 := rfl
  have hBridge1399 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))) = N3.frac (-57068482764964095778526493) (229740107226845056398786560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1401 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1402 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1403 : ((-68134067247344569877183277 : Int) * 1148700536134225281993932800 - (-234468340137246291992063529 : Int) * 287175134033556320498483200) * (1148700536134225281993932800 : Int) = (-38067928852131987516669579 : Int) * 287175134033556320498483200 * 1148700536134225281993932800 := rfl
  have hBridge1404 : (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi))) = N3.frac (-38067928852131987516669579) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1406 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1407 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1408 : ((-27253626898709103315644217 : Int) * 1148700536134225281993932800 - (-234468340139533538344354467 : Int) * 114870053613422528199393280) * (1148700536134225281993932800 : Int) = (-38067928847557494812087703 : Int) * 114870053613422528199393280 * 1148700536134225281993932800 := rfl
  have hBridge1409 : (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo))) = N3.frac (-38067928847557494812087703) (1148700536134225281993932800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1411 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1412 : (14358756701677816024924160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1413 : ((-285342413831765834607214341 : Int) * 1148700536134225281993932800 + (-38067928852131987516669579 : Int) * 1148700536134225281993932800) * (14358756701677816024924160 : Int) = (-4042629283548722776548549 : Int) * 1148700536134225281993932800 * 1148700536134225281993932800 := rfl
  have hBridge1414 : ((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi)))) = N3.frac (-4042629283548722776548549) (14358756701677816024924160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (229740107226845056398786560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1416 : (1148700536134225281993932800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1417 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1418 : ((-57068482764964095778526493 : Int) * 1148700536134225281993932800 + (-38067928847557494812087703 : Int) * 229740107226845056398786560) * (143587567016778160249241600 : Int) = (-40426292834047246713090021 : Int) * 229740107226845056398786560 * 1148700536134225281993932800 := rfl
  have hBridge1419 : ((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo)))) = N3.frac (-40426292834047246713090021) (143587567016778160249241600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1422 : (13693577481916252160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1423 : (-5927157525000 : Int) * (157148464642155793327314923 : Int) * (13693577481916252160000000000000000 : Int) = (-37257748189838005705693577356169823 : Int) * 5223685257689 * 65536000000000000000000000 := rfl
  have hBridge1424 : (q11EdgeS004G036082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-37257748189838005705693577356169823) (13693577481916252160000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (5223685257689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1427 : (109548619855330017280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1428 : (-5927157525000 : Int) * (1257187716482548928405104471 : Int) * (109548619855330017280000000000000000 : Int) = (-298061985363484256487080048547951771 : Int) * 5223685257689 * 524288000000000000000000000 := rfl
  have hBridge1429 : (q11EdgeS004G036082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-298061985363484256487080048547951771) (109548619855330017280000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1431 : (114870053613422528199393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1432 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1433 : ((-117709366320701353813972083 : Int) * 114870053613422528199393280 - (-27253626898709103315644217 : Int) * 287175134033556320498483200) * (574350268067112640996966400 : Int) = (-99150598147857191049723081 : Int) * 287175134033556320498483200 * 114870053613422528199393280 := rfl
  have hBridge1434 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi))) = N3.frac (-99150598147857191049723081) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1436 : (287175134033556320498483200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1437 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1438 : ((-235418732620106748866798697 : Int) * 287175134033556320498483200 - (-68134067247344569877183277 : Int) * 574350268067112640996966400) * (574350268067112640996966400 : Int) = (-99150598125417609112432143 : Int) * 574350268067112640996966400 * 287175134033556320498483200 := rfl
  have hBridge1439 : (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo))) = N3.frac (-99150598125417609112432143) (574350268067112640996966400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (13693577481916252160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1441 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1442 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1443 : ((-37257748189838005705693577356169823 : Int) * 574350268067112640996966400 + (-99150598147857191049723081 : Int) * 13693577481916252160000000000000000) * (3505555835370560552960000000000000000 : Int) = (-10143150761622071886498150779986115313 : Int) * 13693577481916252160000000000000000 * 574350268067112640996966400 := rfl
  have hBridge1444 : ((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)))) = N3.frac (-10143150761622071886498150779986115313) (3505555835370560552960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (109548619855330017280000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1446 : (574350268067112640996966400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1447 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1448 : ((-298061985363484256487080048547951771 : Int) * 574350268067112640996966400 + (-99150598125417609112432143 : Int) * 109548619855330017280000000000000000) * (3505555835370560552960000000000000000 : Int) = (-10143150756518078294454433520087191047 : Int) * 109548619855330017280000000000000000 * 574350268067112640996966400 := rfl
  have hBridge1449 : ((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)))) = N3.frac (-10143150756518078294454433520087191047) (3505555835370560552960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1451 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1452 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1453 : ((-10143150761622071886498150779986115313 : Int) * 1 + (0 : Int) * 3505555835370560552960000000000000000) * (3505555835370560552960000000000000000 : Int) = (-10143150761622071886498150779986115313 : Int) * 3505555835370560552960000000000000000 * 1 := rfl
  have hBridge1454 : (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)))) + (0 : Rat)) = N3.frac (-10143150761622071886498150779986115313) (3505555835370560552960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1456 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1457 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1458 : ((-10143150756518078294454433520087191047 : Int) * 1 + (0 : Int) * 3505555835370560552960000000000000000) * (3505555835370560552960000000000000000 : Int) = (-10143150756518078294454433520087191047 : Int) * 3505555835370560552960000000000000000 * 1 := rfl
  have hBridge1459 : (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)))) + (0 : Rat)) = N3.frac (-10143150756518078294454433520087191047) (3505555835370560552960000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (14358756701677816024924160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1461 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1462 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1463 : ((-4042629283548722776548549 : Int) * 3505555835370560552960000000000000000 - (-10143150756518078294454433520087191047 : Int) * 14358756701677816024924160) * (3505555835370560552960000000000000000 : Int) = (9156180716589190897836135424384066047 : Int) * 14358756701677816024924160 * 3505555835370560552960000000000000000 := rfl
  have hBridge1464 : (((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)))) + (0 : Rat))) = N3.frac (9156180716589190897836135424384066047) (3505555835370560552960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (143587567016778160249241600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1466 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1467 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1468 : ((-40426292834047246713090021 : Int) * 3505555835370560552960000000000000000 - (-10143150761622071886498150779986115313 : Int) * 143587567016778160249241600) * (3505555835370560552960000000000000000 : Int) = (9156180721728340277291851439165802813 : Int) * 143587567016778160249241600 * 3505555835370560552960000000000000000 := rfl
  have hBridge1469 : (((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)))) + (0 : Rat))) = N3.frac (9156180721728340277291851439165802813) (3505555835370560552960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1471 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1475 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1476 : (71793783508389080124620800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1477 : (2 : Int) * (-14614945937923513529586101825560638093 : Int) * (71793783508389080124620800000000000000 : Int) = (-14614945937923513529586101825560638093 : Int) * 1 * 143587567016778160249241600000000000000 := rfl
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi)))))) = N3.frac (-14614945937923513529586101825560638093) (71793783508389080124620800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1480 : (143587567016778160249241600000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1481 : (71793783508389080124620800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1482 : (2 : Int) * (-14614945767853871147654568465971398477 : Int) * (71793783508389080124620800000000000000 : Int) = (-14614945767853871147654568465971398477 : Int) * 1 * 143587567016778160249241600000000000000 := rfl
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo)))))) = N3.frac (-14614945767853871147654568465971398477) (71793783508389080124620800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1485 : (71793783508389080124620800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1486 : (1794844587709727003115520000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1487 : ((9156180716589190897836135424384066047 : Int) * 71793783508389080124620800000000000000 - (-14614945767853871147654568465971398477 : Int) * 3505555835370560552960000000000000000) * (1794844587709727003115520000000000000000 : Int) = (5053338171090012518383465548933926777989 : Int) * 3505555835370560552960000000000000000 * 71793783508389080124620800000000000000 := rfl
  have hBridge1488 : ((((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))))))) = N3.frac (5053338171090012518383465548933926777989) (1794844587709727003115520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (3505555835370560552960000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1490 : (71793783508389080124620800000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1491 : (1794844587709727003115520000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1492 : ((9156180721728340277291851439165802813 : Int) * 71793783508389080124620800000000000000 - (-14614945937923513529586101825560638093 : Int) * 3505555835370560552960000000000000000) * (1794844587709727003115520000000000000000 : Int) = (5053338177972998060213080482491906992581 : Int) * 3505555835370560552960000000000000000 * 71793783508389080124620800000000000000 := rfl
  have hBridge1493 : ((((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))))))) = N3.frac (5053338177972998060213080482491906992581) (1794844587709727003115520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (1794844587709727003115520000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1495 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1496 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1497 : ((5053338171090012518383465548933926777989 : Int) * 114870053613422528199393280000000000000 - (-33387513461246534225493047568425105607 : Int) * 1794844587709727003115520000000000000000) * (14358756701677816024924160000000000000000 : Int) = (44600144551375916925254355337524552424787 : Int) * 1794844587709727003115520000000000000000 * 114870053613422528199393280000000000000 := rfl
  have hBridge1498 : (((((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)))))) = N3.frac (44600144551375916925254355337524552424787) (14358756701677816024924160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (1794844587709727003115520000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1500 : (114870053613422528199393280000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1501 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1502 : ((5053338177972998060213080482491906992581 : Int) * 114870053613422528199393280000000000000 - (-33387513488797393284628410720342105607 : Int) * 1794844587709727003115520000000000000000) * (14358756701677816024924160000000000000000 : Int) = (44600144609883658642283195199978019141523 : Int) * 1794844587709727003115520000000000000000 * 114870053613422528199393280000000000000 := rfl
  have hBridge1503 : (((((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)))))) = N3.frac (44600144609883658642283195199978019141523) (14358756701677816024924160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1505 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1506 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1507 : (2 : Int) * (4094268425 : Int) * (4294967296 : Int) = (4094268425 : Int) * 1 * 8589934592 := rfl
  have hBridge1508 : ((2 : Rat) * q11LiteralS004G036082FS48.d.lo) = N3.frac (4094268425) (4294967296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1510 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1511 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1512 : (2 : Int) * (524066359227 : Int) * (549755813888 : Int) = (524066359227 : Int) * 1 * 1099511627776 := rfl
  have hBridge1513 : ((2 : Rat) * q11LiteralS004G036082FS48.d.hi) = N3.frac (524066359227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1515 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1516 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1517 : ((44600144551375916925254355337524552424787 : Int) * 549755813888 - (524066359227 : Int) * 14358756701677816024924160000000000000000) * (14358756701677816024924160000000000000000 : Int) = (30912355977651779236022340337524552424787 : Int) * 14358756701677816024924160000000000000000 * 549755813888 := rfl
  have hBridge1518 : ((((((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS004G036082FS48.d.hi)) = N3.frac (30912355977651779236022340337524552424787) (14358756701677816024924160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1520 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1521 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1522 : ((44600144609883658642283195199978019141523 : Int) * 4294967296 - (4094268425 : Int) * 14358756701677816024924160000000000000000) * (14358756701677816024924160000000000000000 : Int) = (30912356057759459493595195199978019141523 : Int) * 14358756701677816024924160000000000000000 * 4294967296 := rfl
  have hBridge1523 : ((((((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS004G036082FS48.d.lo)) = N3.frac (30912356057759459493595195199978019141523) (14358756701677816024924160000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS004G036082D.lo = N3.frac (30912355977651779236022340337524552424787) (14358756701677816024924160000000000000000) := rfl
  have hBridge1525 : q11EdgeS004G036082D.hi = N3.frac (30912356057759459493595195199978019141523) (14358756701677816024924160000000000000000) := rfl
  have hInt1526 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1527 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1528 : (30912355977651779236022340337524552424787 : Int) * 14358756701677816024924160000000000000000 = (30912355977651779236022340337524552424787 : Int) * 14358756701677816024924160000000000000000 := rfl
  have hBridge1529 : ((((((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.hi)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS004G036082FS48.d.hi)) = q11EdgeS004G036082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1531 : (14358756701677816024924160000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt1532 : (30912356057759459493595195199978019141523 : Int) * 14358756701677816024924160000000000000000 = (30912356057759459493595195199978019141523 : Int) * 14358756701677816024924160000000000000000 := rfl
  have hBridge1533 : ((((((((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.hi)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.lo))) + (((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E2.l.hi) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E2.a.lo)))) - (((q11EdgeS004G036082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * q11EdgeS004G036082E0.l.lo) + (q11EdgeS004G036082Yp * q11EdgeS004G036082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 0 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 0 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 5 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 5 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 6 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 6 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 7 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 7 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082PE.getD 8 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 0 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 1 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 2 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 4 dflt).l.hi) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 4 dflt).a.lo)) - ((q11EdgeS004G036082Xp * (q11EdgeS004G036082FE.getD 3 dflt).l.lo) + (q11EdgeS004G036082Yp * (q11EdgeS004G036082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS004G036082FS48.d.lo)) = q11EdgeS004G036082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS004G036082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS004G036082C q11LiteralS004G036082S = q11EdgeS004G036082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS004G036082C q11LiteralS004G036082S q11EdgeS004G036082X q11EdgeS004G036082Y q11EdgeS004G036082PE q11EdgeS004G036082FE q11EdgeS004G036082E0 q11EdgeS004G036082E2 q11LiteralS004G036082FS48 q11EdgeS004G036082W
    q11EdgeS004G036082X_exact q11EdgeS004G036082Y_exact q11EdgeS004G036082PE_exact q11EdgeS004G036082FE_exact q11EdgeS004G036082E0_exact q11EdgeS004G036082E2_exact q11LiteralS004G036082FS48_exact q11EdgeS004G036082WCore_exact
theorem q11EdgeS004G036082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS004G036082C q11LiteralS004G036082S = (q11EdgeS004G036082W, q11EdgeS004G036082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS004G036082C q11LiteralS004G036082S q11EdgeS004G036082X q11EdgeS004G036082Y q11EdgeS004G036082Xp q11EdgeS004G036082Yp q11EdgeS004G036082PE q11EdgeS004G036082FE q11EdgeS004G036082E0 q11EdgeS004G036082E2 q11LiteralS004G036082FS48 q11EdgeS004G036082W q11EdgeS004G036082D
    q11EdgeS004G036082X_exact q11EdgeS004G036082Y_exact q11EdgeS004G036082Xp_exact q11EdgeS004G036082Yp_exact q11EdgeS004G036082PE_exact q11EdgeS004G036082FE_exact q11EdgeS004G036082E0_exact q11EdgeS004G036082E2_exact q11LiteralS004G036082FS48_exact q11EdgeS004G036082WCore_exact q11EdgeS004G036082DCore_exact
def q11EdgeS004G036082TAtanMagnitude : Rat := ((1187008 : Rat) / 1953125)
def q11EdgeS004G036082TAtanReduced : Rat := ((1187008 : Rat) / 1953125)
def q11EdgeS004G036082TAtanRatio : Rat := ((420891 : Rat) / 5093258)
def q11EdgeS004G036082TAtanDown : Rat := ((90860221203 : Rat) / 1099511627776)
def q11EdgeS004G036082TAtanUp : Rat := ((22715055301 : Rat) / 274877906944)
def q11EdgeS004G036082TAtanIndex : Nat := 2
theorem q11EdgeS004G036082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS004G036082T = q11EdgeS004G036082TAtanMagnitude := by
  have hBridge1 : q11LiteralS004G036082T = N3.frac (1187008) (1953125) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt5 : (0 : Int) * 1953125 ≤ (1187008 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1187008 rfl
  have hBridge6 : (0 : Rat) ≤ q11LiteralS004G036082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G036082TAtanMagnitude = N3.frac (1187008) (1953125) := rfl
  have hInt8 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1187008 : Int) * 1953125 = (1187008 : Int) * 1953125 := rfl
  have hBridge11 : q11LiteralS004G036082T = q11EdgeS004G036082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS004G036082TAtanReduced_exact : q11AtanPArg082 q11EdgeS004G036082TAtanMagnitude = q11EdgeS004G036082TAtanReduced := by
  have hBridge1 : q11EdgeS004G036082TAtanMagnitude = N3.frac (1187008) (1953125) := rfl
  have hBridge2 : q11EdgeS004G036082TAtanReduced = N3.frac (1187008) (1953125) := rfl
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : (1187008 : Int) * 1 ≤ (1 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 766117 rfl
  have hBridge7 : q11EdgeS004G036082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS004G036082TAtanMagnitude) = q11EdgeS004G036082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS004G036082TAtanMagnitude) = N3.frac (1187008) (1953125) := hBridge8.trans hBridge1
  have hInt10 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187008 : Int) * 1953125 = (1187008 : Int) * 1953125 := rfl
  have hBridge13 : (q11AtanPArg082 q11EdgeS004G036082TAtanMagnitude) = q11EdgeS004G036082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G036082TAtanIndex_exact : atIdx q11EdgeS004G036082TAtanReduced = q11EdgeS004G036082TAtanIndex := by
  have hBridge1 : q11EdgeS004G036082TAtanReduced = N3.frac (1187008) (1953125) := rfl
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
  have hInt26 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt27 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt28 : (1 : Int) * 1953125 ≤ (1187008 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7542939 rfl
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt31 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt32 : (3 : Int) * 1953125 ≤ (1187008 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3636689 rfl
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G036082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1187008 : Int) * 8 < (5 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269560 rfl
  have hBridge37 : q11EdgeS004G036082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS004G036082TAtanIndex]
theorem q11EdgeS004G036082TAtanRatio_exact : (q11EdgeS004G036082TAtanReduced - (q11EdgeS004G036082TAtanIndex : Rat) / 4) / (1 + q11EdgeS004G036082TAtanReduced * ((q11EdgeS004G036082TAtanIndex : Rat) / 4)) = q11EdgeS004G036082TAtanRatio := by
  have hBridge1 : q11EdgeS004G036082TAtanReduced = N3.frac (1187008) (1953125) := rfl
  have hBridge2 : q11EdgeS004G036082TAtanRatio = N3.frac (420891) (5093258) := rfl
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS004G036082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G036082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS004G036082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge13 : ((q11EdgeS004G036082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3906250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : ((1187008 : Int) * 2 - (1 : Int) * 1953125) * (3906250 : Int) = (420891 : Int) * 1953125 * 2 := rfl
  have hBridge18 : (q11EdgeS004G036082TAtanReduced - ((q11EdgeS004G036082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (420891) (3906250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1187008 : Int) * (1 : Int) * (1953125 : Int) = (593504 : Int) * 1953125 * 2 := rfl
  have hBridge23 : (q11EdgeS004G036082TAtanReduced * ((q11EdgeS004G036082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (593504) (1953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1953125 + (593504 : Int) * 1) * (1953125 : Int) = (2546629 : Int) * 1 * 1953125 := rfl
  have hBridge28 : ((1 : Rat) + (q11EdgeS004G036082TAtanReduced * ((q11EdgeS004G036082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (2546629) (1953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3906250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5093258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2546629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (420891 : Int) * 1953125 * (5093258 : Int) = (420891 : Int) * 3906250 * (2546629 : Int) := rfl
  have hBridge34 : ((q11EdgeS004G036082TAtanReduced - ((q11EdgeS004G036082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082TAtanReduced * ((q11EdgeS004G036082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (420891) (5093258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (5093258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5093258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (420891 : Int) * 5093258 = (420891 : Int) * 5093258 := rfl
  have hBridge38 : ((q11EdgeS004G036082TAtanReduced - ((q11EdgeS004G036082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G036082TAtanReduced * ((q11EdgeS004G036082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G036082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G036082TAtanDown_exact : rdn q11EdgeS004G036082TAtanRatio = q11EdgeS004G036082TAtanDown := by
  have hBridge1 : q11EdgeS004G036082TAtanRatio = N3.frac (420891) (5093258) := rfl
  have hInt2 : 0 < (5093258 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (90860221203 : Int) * 5093258 ≤ (420891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2319042 rfl
  have hInt4 : (420891 : Int) * 1099511627776 < ((90860221203 : Int)+1) * 5093258 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2774215 rfl
  have hBridge5 : ⌊q11EdgeS004G036082TAtanRatio * (1099511627776 : Rat)⌋ = (90860221203 : Int) := N3.floor_mul (90860221203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS004G036082TAtanRatio) = N3.frac (90860221203) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (90860221203 : Int) * 1099511627776 = (90860221203 : Int) * 1099511627776 := rfl
  have hBridge11 : (rdn q11EdgeS004G036082TAtanRatio) = q11EdgeS004G036082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS004G036082TAtanUp_exact : rup q11EdgeS004G036082TAtanRatio = q11EdgeS004G036082TAtanUp := by
  have hBridge1 : q11EdgeS004G036082TAtanRatio = N3.frac (420891) (5093258) := rfl
  have hBridge2 : (-q11EdgeS004G036082TAtanRatio) = N3.frac (-420891) (5093258) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (420891) (5093258))
  have hInt3 : 0 < (5093258 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt4 : (-90860221204 : Int) * 5093258 ≤ (-420891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2774216 rfl
  have hInt5 : (-420891 : Int) * 1099511627776 < ((-90860221204 : Int)+1) * 5093258 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2319041 rfl
  have hBridge6 : ⌊(-q11EdgeS004G036082TAtanRatio) * (1099511627776 : Rat)⌋ = (-90860221204 : Int) := N3.floor_mul (-90860221204 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS004G036082TAtanRatio) = N3.frac (90860221204) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G036082TAtanUp = N3.frac (22715055301) (274877906944) := rfl
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (90860221204 : Int) * 274877906944 = (22715055301 : Int) * 1099511627776 := rfl
  have hBridge12 : (rup q11EdgeS004G036082TAtanRatio) = q11EdgeS004G036082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS004G036082TAtanH0 : Rat := ((991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G036082TAtanH1 : Rat := ((819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G036082TAtanH2 : Rat := ((135387124034440371169200876454306025285071751526728585178474744106033235957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G036082TAtanH3 : Rat := ((15991607366703704941702631350423347649827279423351 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G036082TAtanH4 : Rat := ((13223883797587398104863055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G036082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G036082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G036082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G036082TAtanP1 : Rat := ((8255579797058090767209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G036082TAtanP2 : Rat := ((68154597785593707137329075490380930229649681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G036082TAtanP3 : Rat := ((562655720555367499167454571094246580556301382987798207528592110329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G036082TAtanP4 : Rat := ((4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G036082TAtanP5 : Rat := ((38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G036082TAtanP6 : Rat := ((316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G036082TAtanH6_exact : hsum (-q11EdgeS004G036082TAtanDown ^ 2) 6 0 = q11EdgeS004G036082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS004G036082TAtanH6 = N3.frac (0) (1) := rfl
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge6 : (0 : Rat) = q11EdgeS004G036082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS004G036082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS004G036082TAtanH5_exact : hsum (-q11EdgeS004G036082TAtanDown ^ 2) 5 1 = q11EdgeS004G036082TAtanH5 := by
  have hBridge1 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (-8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082TAtanH6 = N3.frac (0) (1) := rfl
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (-8255579797058090767209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082TAtanH5 = N3.frac (1) (11) := rfl
  have hInt23 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH6)) = q11EdgeS004G036082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS004G036082TAtanDown ^ 2) 5 0 q11EdgeS004G036082TAtanH6 q11EdgeS004G036082TAtanH5
    q11EdgeS004G036082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f7d82499dfd111d4 : q11EdgeS004G036082TAtanH4 = N3.frac (13223883797587398104863055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanH4_exact : hsum (-q11EdgeS004G036082TAtanDown ^ 2) 4 2 = q11EdgeS004G036082TAtanH4 := by
  have hBridge1 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (-8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082TAtanH5 = N3.frac (1) (11) := rfl
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-8255579797058090767209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8255579797058090767209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH5) = N3.frac (-8255579797058090767209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8255579797058090767209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13223883797587398104863055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH5)) = N3.frac (13223883797587398104863055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082TAtanH4 = N3.frac (13223883797587398104863055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7d82499dfd111d4
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13223883797587398104863055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13223883797587398104863055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH5)) = q11EdgeS004G036082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS004G036082TAtanDown ^ 2) 4 1 q11EdgeS004G036082TAtanH5 q11EdgeS004G036082TAtanH4
    q11EdgeS004G036082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_a52bafeebaf34042 : q11EdgeS004G036082TAtanH3 = N3.frac (15991607366703704941702631350423347649827279423351) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanH3_exact : hsum (-q11EdgeS004G036082TAtanDown ^ 2) 3 3 = q11EdgeS004G036082TAtanH3 := by
  have hBridge1 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (-8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082TAtanH4 = N3.frac (13223883797587398104863055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7d82499dfd111d4
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-8255579797058090767209 : Int) * (13223883797587398104863055 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12130091990889594076843115636537938055425507055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH4) = N3.frac (-12130091990889594076843115636537938055425507055) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12130091990889594076843115636537938055425507055 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15991607366703704941702631350423347649827279423351 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH4)) = N3.frac (15991607366703704941702631350423347649827279423351) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082TAtanH3 = N3.frac (15991607366703704941702631350423347649827279423351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a52bafeebaf34042
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (15991607366703704941702631350423347649827279423351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15991607366703704941702631350423347649827279423351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH4)) = q11EdgeS004G036082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS004G036082TAtanDown ^ 2) 3 2 q11EdgeS004G036082TAtanH4 q11EdgeS004G036082TAtanH3
    q11EdgeS004G036082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f5512c99ea0f30ee : q11EdgeS004G036082TAtanH2 = N3.frac (135387124034440371169200876454306025285071751526728585178474744106033235957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanH2_exact : hsum (-q11EdgeS004G036082TAtanDown ^ 2) 2 4 = q11EdgeS004G036082TAtanH2 := by
  have hBridge1 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (-8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082TAtanH3 = N3.frac (15991607366703704941702631350423347649827279423351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a52bafeebaf34042
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-8255579797058090767209 : Int) * (15991607366703704941702631350423347649827279423351 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-132019990699044441742606220579740086728901706538814919377786678699697359 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH3) = N3.frac (-132019990699044441742606220579740086728901706538814919377786678699697359) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-132019990699044441742606220579740086728901706538814919377786678699697359 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135387124034440371169200876454306025285071751526728585178474744106033235957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH3)) = N3.frac (135387124034440371169200876454306025285071751526728585178474744106033235957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082TAtanH2 = N3.frac (135387124034440371169200876454306025285071751526728585178474744106033235957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5512c99ea0f30ee
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135387124034440371169200876454306025285071751526728585178474744106033235957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135387124034440371169200876454306025285071751526728585178474744106033235957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH3)) = q11EdgeS004G036082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS004G036082TAtanDown ^ 2) 2 3 q11EdgeS004G036082TAtanH3 q11EdgeS004G036082TAtanH2
    q11EdgeS004G036082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_42af632417cd12ec : q11EdgeS004G036082TAtanH1 = N3.frac (819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanH1_exact : hsum (-q11EdgeS004G036082TAtanDown ^ 2) 1 5 = q11EdgeS004G036082TAtanH1 := by
  have hBridge1 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (-8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082TAtanH2 = N3.frac (135387124034440371169200876454306025285071751526728585178474744106033235957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5512c99ea0f30ee
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-8255579797058090767209 : Int) * (135387124034440371169200876454306025285071751526728585178474744106033235957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1117699205960523802331016708791043419263475378239945584282610817299441512654692582251395055334013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH2) = N3.frac (-1117699205960523802331016708791043419263475378239945584282610817299441512654692582251395055334013) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1117699205960523802331016708791043419263475378239945584282610817299441512654692582251395055334013 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH2)) = N3.frac (819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082TAtanH1 = N3.frac (819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42af632417cd12ec
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH2)) = q11EdgeS004G036082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS004G036082TAtanDown ^ 2) 1 4 q11EdgeS004G036082TAtanH2 q11EdgeS004G036082TAtanH1
    q11EdgeS004G036082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_730279d51660d5d2 : q11EdgeS004G036082TAtanH0 = N3.frac (991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanH0_exact : hsum (-q11EdgeS004G036082TAtanDown ^ 2) 0 6 = q11EdgeS004G036082TAtanH0 := by
  have hBridge1 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (-8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G036082TAtanH1 = N3.frac (819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42af632417cd12ec
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-8255579797058090767209 : Int) * (819001911211668810315090306748904433864250814972591479676763186559656269887582534012086218304579721 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2253778543983672423486735960203736028347531559237302486251194532225533313928454619641780390413496787521155044077064389563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH1) = N3.frac (-2253778543983672423486735960203736028347531559237302486251194532225533313928454619641780390413496787521155044077064389563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2253778543983672423486735960203736028347531559237302486251194532225533313928454619641780390413496787521155044077064389563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH1)) = N3.frac (991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G036082TAtanH0 = N3.frac (991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_730279d51660d5d2
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS004G036082TAtanDown ^ 2)) * q11EdgeS004G036082TAtanH1)) = q11EdgeS004G036082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS004G036082TAtanDown ^ 2) 0 5 q11EdgeS004G036082TAtanH1 q11EdgeS004G036082TAtanH0
    q11EdgeS004G036082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS004G036082TAtanP0_exact : (q11EdgeS004G036082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G036082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS004G036082TAtanP0 = N3.frac (1) (1) := rfl
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G036082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_af7accf54d06f3ff : q11EdgeS004G036082TAtanP1 = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanP1_exact : (q11EdgeS004G036082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G036082TAtanP1 := by
  have hBridge1 : q11EdgeS004G036082TAtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge9 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (8255579797058090767209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS004G036082TAtanP0 * (q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS004G036082TAtanP1 = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af7accf54d06f3ff
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8255579797058090767209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8255579797058090767209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082TAtanP0 * (q11EdgeS004G036082TAtanDown ^ 2)) = q11EdgeS004G036082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082TAtanDown ^ 2) 0 q11EdgeS004G036082TAtanP0 q11EdgeS004G036082TAtanP1 q11EdgeS004G036082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_590ade8df71c1dce : q11EdgeS004G036082TAtanP2 = N3.frac (68154597785593707137329075490380930229649681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanP2_exact : (q11EdgeS004G036082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G036082TAtanP2 := by
  have hBridge1 : q11EdgeS004G036082TAtanP1 = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af7accf54d06f3ff
  have hBridge2 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge9 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8255579797058090767209 : Int) * (8255579797058090767209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (68154597785593707137329075490380930229649681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS004G036082TAtanP1 * (q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (68154597785593707137329075490380930229649681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS004G036082TAtanP2 = N3.frac (68154597785593707137329075490380930229649681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_590ade8df71c1dce
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68154597785593707137329075490380930229649681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (68154597785593707137329075490380930229649681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082TAtanP1 * (q11EdgeS004G036082TAtanDown ^ 2)) = q11EdgeS004G036082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082TAtanDown ^ 2) 1 q11EdgeS004G036082TAtanP1 q11EdgeS004G036082TAtanP2 q11EdgeS004G036082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_53c51c4b195507f4 : q11EdgeS004G036082TAtanP3 = N3.frac (562655720555367499167454571094246580556301382987798207528592110329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanP3_exact : (q11EdgeS004G036082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G036082TAtanP3 := by
  have hBridge1 : q11EdgeS004G036082TAtanP2 = N3.frac (68154597785593707137329075490380930229649681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_590ade8df71c1dce
  have hBridge2 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge9 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (68154597785593707137329075490380930229649681 : Int) * (8255579797058090767209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (562655720555367499167454571094246580556301382987798207528592110329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS004G036082TAtanP2 * (q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (562655720555367499167454571094246580556301382987798207528592110329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS004G036082TAtanP3 = N3.frac (562655720555367499167454571094246580556301382987798207528592110329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53c51c4b195507f4
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (562655720555367499167454571094246580556301382987798207528592110329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (562655720555367499167454571094246580556301382987798207528592110329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082TAtanP2 * (q11EdgeS004G036082TAtanDown ^ 2)) = q11EdgeS004G036082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082TAtanDown ^ 2) 2 q11EdgeS004G036082TAtanP2 q11EdgeS004G036082TAtanP3 q11EdgeS004G036082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c870697216b02cb : q11EdgeS004G036082TAtanP4 = N3.frac (4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanP4_exact : (q11EdgeS004G036082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G036082TAtanP4 := by
  have hBridge1 : q11EdgeS004G036082TAtanP3 = N3.frac (562655720555367499167454571094246580556301382987798207528592110329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53c51c4b195507f4
  have hBridge2 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge9 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (562655720555367499167454571094246580556301382987798207528592110329 : Int) * (8255579797058090767209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS004G036082TAtanP3 * (q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS004G036082TAtanP4 = N3.frac (4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c870697216b02cb
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082TAtanP3 * (q11EdgeS004G036082TAtanDown ^ 2)) = q11EdgeS004G036082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082TAtanDown ^ 2) 3 q11EdgeS004G036082TAtanP3 q11EdgeS004G036082TAtanP4 q11EdgeS004G036082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_002677efc4b54444 : q11EdgeS004G036082TAtanP5 = N3.frac (38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanP5_exact : (q11EdgeS004G036082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G036082TAtanP5 := by
  have hBridge1 : q11EdgeS004G036082TAtanP4 = N3.frac (4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3c870697216b02cb
  have hBridge2 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge9 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4645049199316054648518846286630543358175453536947566748943047264446698338705635983401761 : Int) * (8255579797058090767209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS004G036082TAtanP4 * (q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS004G036082TAtanP5 = N3.frac (38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_002677efc4b54444
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082TAtanP4 * (q11EdgeS004G036082TAtanDown ^ 2)) = q11EdgeS004G036082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082TAtanDown ^ 2) 4 q11EdgeS004G036082TAtanP4 q11EdgeS004G036082TAtanP5 q11EdgeS004G036082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_8528e4ee83ed92d4 : q11EdgeS004G036082TAtanP6 = N3.frac (316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanP6_exact : (q11EdgeS004G036082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G036082TAtanP6 := by
  have hBridge1 : q11EdgeS004G036082TAtanP5 = N3.frac (38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_002677efc4b54444
  have hBridge2 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (90860221203 : Int) * (90860221203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8255579797058090767209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS004G036082TAtanDown ^ 2) = (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanDown) := pow_two q11EdgeS004G036082TAtanDown
  have hBridge9 : (q11EdgeS004G036082TAtanDown ^ 2) = N3.frac (8255579797058090767209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (38347574326214481445771944150259015567171717984145476479276008880434118693809768969990201580110602486171655049 : Int) * (8255579797058090767209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS004G036082TAtanP5 * (q11EdgeS004G036082TAtanDown ^ 2)) = N3.frac (316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS004G036082TAtanP6 = N3.frac (316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8528e4ee83ed92d4
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G036082TAtanP5 * (q11EdgeS004G036082TAtanDown ^ 2)) = q11EdgeS004G036082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G036082TAtanDown ^ 2) 5 q11EdgeS004G036082TAtanP5 q11EdgeS004G036082TAtanP6 q11EdgeS004G036082TAtanP5_exact hBridge19
def q11EdgeS004G036082TAtanSeries : QI := ⟨((1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053 : Rat) / (5005 * 2 ^ 520)), ((1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G036082TAtanShifted : QI := ⟨((894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Rat) / (477313995361328125 * 2 ^ 520)), ((178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G036082TAtanPositive : QI := ⟨((894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Rat) / (477313995361328125 * 2 ^ 520)), ((178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G036082TAtanValue : QI := ⟨((75055022253 : Rat) / 137438953472), ((300220089013 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2254ad0644bd9949 : q11EdgeS004G036082TAtanSeries.lo = N3.frac (1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_4dc478723d13be58 : q11EdgeS004G036082TAtanSeries.hi = N3.frac (1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS004G036082TAtanSeries_exact : atser q11EdgeS004G036082TAtanRatio = q11EdgeS004G036082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS004G036082TAtanRatio q11EdgeS004G036082TAtanDown q11EdgeS004G036082TAtanUp q11EdgeS004G036082TAtanH0 q11EdgeS004G036082TAtanP6 q11EdgeS004G036082TAtanSeries
    q11EdgeS004G036082TAtanDown_exact q11EdgeS004G036082TAtanUp_exact q11EdgeS004G036082TAtanH0_exact q11EdgeS004G036082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS004G036082TAtanSeries.lo = N3.frac (1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2254ad0644bd9949
      have hBridge3 : q11EdgeS004G036082TAtanSeries.hi = N3.frac (1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dc478723d13be58
      have hBridge4 : q11EdgeS004G036082TAtanDown = N3.frac (90860221203) (1099511627776) := rfl
      have hBridge5 : q11EdgeS004G036082TAtanUp = N3.frac (22715055301) (274877906944) := rfl
      have hBridge6 : q11EdgeS004G036082TAtanH0 = N3.frac (991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_730279d51660d5d2
      have hBridge7 : q11EdgeS004G036082TAtanP6 = N3.frac (316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8528e4ee83ed92d4
      have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
      have hInt10 : (0 : Int) * 1099511627776 ≤ (90860221203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90860221203 rfl
      have hBridge11 : (0 : Rat) ≤ q11EdgeS004G036082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (90860221203 : Int) * (991912424519476134594042145260955835588589198680013749953552657735923801162555405312771680622439568315301566165430720560197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (90125382305843642570894069924315105380792914294762564935861325457594585733182372687461756302388927902628130351443375761871179497256991 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanH0) = N3.frac (90125382305843642570894069924315105380792914294762564935861325457594585733182372687461756302388927902628130351443375761871179497256991) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := rfl
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (90860221203 : Int) * (316581459873679800525760163664161648998387377210059041303195301727052506422847872773791785891284339417337876270074379308065708488241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (28764661472891215113363484170251210431542720483588965489498438505630318662775535973444722847146509589229051571289202673193776355300491984373923 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanP6) = N3.frac (28764661472891215113363484170251210431542720483588965489498438505630318662775535973444722847146509589229051571289202673193776355300491984373923) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt30 : (28764661472891215113363484170251210431542720483588965489498438505630318662775535973444722847146509589229051571289202673193776355300491984373923 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (28764661472891215113363484170251210431542720483588965489498438505630318662775535973444722847146509589229051571289202673193776355300491984373923 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (28764661472891215113363484170251210431542720483588965489498438505630318662775535973444722847146509589229051571289202673193776355300491984373923) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt35 : ((90125382305843642570894069924315105380792914294762564935861325457594585733182372687461756302388927902628130351443375761871179497256991 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (28764661472891215113363484170251210431542720483588965489498438505630318662775535973444722847146509589229051571289202673193776355300491984373923 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanH0) - ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt40 : ((90125382305843642570894069924315105380792914294762564935861325457594585733182372687461756302388927902628130351443375761871179497256991 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (28764661472891215113363484170251210431542720483588965489498438505630318662775535973444722847146509589229051571289202673193776355300491984373923 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1416413721738270778954515570671512317244416940861827506941118864441623313664729882672078264361538548813791517622176473149736013051423542800514209746649013353763 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanH0) + ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1416413721738270778954515570671512317244416940861827506941118864441623313664729882672078264361538548813791517622176473149736013051423542800514209746649013353763) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt43 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt45 : ((22715055301 : Int) * 1099511627776 - (90860221203 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
      have hBridge46 : (q11EdgeS004G036082TAtanUp - q11EdgeS004G036082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt48 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt49 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt50 : ((1416413721738270778954515570671512317244416940861827506941118864441623313664729882672078264361538548813791517622176473149736013051423542800514209746649013353763 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanH0) + ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS004G036082TAtanUp - q11EdgeS004G036082TAtanDown)) = N3.frac (1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanH0) - ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS004G036082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanH0) + ((q11EdgeS004G036082TAtanDown * q11EdgeS004G036082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS004G036082TAtanUp - q11EdgeS004G036082TAtanDown)) = q11EdgeS004G036082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_202f2cd9207478b8 : q11EdgeS004G036082TAtanShifted.lo = N3.frac (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_51790dc8f36be689 : q11EdgeS004G036082TAtanShifted.hi = N3.frac (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS004G036082TAtanShifted_exact : atanS q11EdgeS004G036082TAtanReduced = q11EdgeS004G036082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS004G036082TAtanReduced q11EdgeS004G036082TAtanRatio q11EdgeS004G036082TAtanIndex q11EdgeS004G036082TAtanSeries q11EdgeS004G036082TAtanShifted
    q11EdgeS004G036082TAtanIndex_exact q11EdgeS004G036082TAtanRatio_exact q11EdgeS004G036082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS004G036082TAtanShifted.lo = N3.frac (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_202f2cd9207478b8
      have hBridge3 : q11EdgeS004G036082TAtanShifted.hi = N3.frac (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51790dc8f36be689
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := rfl
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (463647609000806116214 : Rat) = N3.frac (463647609000806116214) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (463647609000806116214 : Int)
      have hInt9 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt11 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt13 : (463647609000806116214 : Int) * 1 * (500000000000000000000 : Int) = (231823804500403058107 : Int) * 1 * (1000000000000000000000 : Int) := rfl
      have hBridge14 : ((463647609000806116214 : Rat) / ((10 : Rat)^21)) = N3.frac (231823804500403058107) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (463647609000806116215 : Rat) = N3.frac (463647609000806116215) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (463647609000806116215 : Int)
      have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt18 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt20 : (463647609000806116215 : Int) * 1 * (200000000000000000000 : Int) = (92729521800161223243 : Int) * 1 * (1000000000000000000000 : Int) := rfl
      have hBridge21 : ((463647609000806116215 : Rat) / ((10 : Rat)^21)) = N3.frac (92729521800161223243) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS004G036082TAtanSeries.lo = N3.frac (1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2254ad0644bd9949
      have hBridge23 : q11EdgeS004G036082TAtanSeries.hi = N3.frac (1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4dc478723d13be58
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt25 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((231823804500403058107 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1416413721738248630165181444435875027361605847429795219046346500938196399867080547326707927198838996377199214809792766780026120365365183592720628367821045433053 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Int) * 500000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS004G036082TAtanSeries.lo) = N3.frac (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt30 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt32 : ((92729521800161223243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1416413721753895130448847111789577211379531738222099240645157045051673394247654868224871191290240680859624294937831406939998653199015259918789047614606995684643 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS004G036082TAtanSeries.hi) = N3.frac (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS004G036082TAtanSeries.lo) = q11EdgeS004G036082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt39 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt40 : (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS004G036082TAtanSeries.hi) = q11EdgeS004G036082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS004G036082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_a835cd1855c3db28 : q11EdgeS004G036082TAtanPositive.lo = N3.frac (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_468673893e5e67ea : q11EdgeS004G036082TAtanPositive.hi = N3.frac (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G036082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G036082TAtanPositive_exact : atanP q11EdgeS004G036082TAtanMagnitude = q11EdgeS004G036082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G036082TAtanMagnitude q11EdgeS004G036082TAtanReduced q11EdgeS004G036082TAtanShifted q11EdgeS004G036082TAtanPositive q11EdgeS004G036082TAtanReduced_exact q11EdgeS004G036082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS004G036082TAtanMagnitude = N3.frac (1187008) (1953125) := rfl
  have hBridge2 : q11EdgeS004G036082TAtanShifted.lo = N3.frac (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_202f2cd9207478b8
  have hBridge3 : q11EdgeS004G036082TAtanShifted.hi = N3.frac (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51790dc8f36be689
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (1187008 : Int) * 1 ≤ (1 : Int) * 1953125 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 766117 rfl
  have hBridge8 : q11EdgeS004G036082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G036082TAtanPositive.lo = N3.frac (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a835cd1855c3db28
  have hBridge10 : q11EdgeS004G036082TAtanPositive.hi = N3.frac (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_468673893e5e67ea
  have hInt11 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS004G036082TAtanShifted.lo = q11EdgeS004G036082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt17 : (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS004G036082TAtanShifted.hi = q11EdgeS004G036082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS004G036082TAtanValue_exact : atanI q11LiteralS004G036082T = q11EdgeS004G036082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS004G036082T q11EdgeS004G036082TAtanMagnitude q11EdgeS004G036082TAtanPositive q11EdgeS004G036082TAtanValue q11EdgeS004G036082TAtanMagnitude_exact q11EdgeS004G036082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS004G036082T = N3.frac (1187008) (1953125) := rfl
  have hBridge2 : q11EdgeS004G036082TAtanPositive.lo = N3.frac (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a835cd1855c3db28
  have hBridge3 : q11EdgeS004G036082TAtanPositive.hi = N3.frac (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_468673893e5e67ea
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1953125 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1953124 rfl
  have hInt7 : (0 : Int) * 1953125 ≤ (1187008 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1187008 rfl
  have hBridge8 : (0 : Rat) ≤ q11LiteralS004G036082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt10 : (600440178024 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1097490537476701021269251061275962163241122213010512587649249233680086027053091839425890006760520158087139088126214748859926749898066978138603353635767199947154686316518572032 rfl
  have hInt11 : (894688452985424753302580379896688087382707372258848978536162799519132338090169141057631227389296340865397520991075228067503507579153603062044371555126167749838546762427681357 : Int) * 1099511627776 < ((600440178024 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 540841461775317984672350381986251212443307131034041339487138096052028938047447775293186674448594872566879697279629066680186487003148661084587574422715488052845313683481427967 rfl
  have hBridge12 : (rdn q11EdgeS004G036082TAtanPositive.lo) = N3.frac (600440178024) 1099511627776 := root129_rdn_cert (600440178024 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt14 : ((600440178026 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219962601634109635954061516113830858475451636091364379422854921960404700847515254559647667922297020036588543272307024959044304554507161331162960054777421085114619584822902783 rfl
  have hInt15 : (178937690597383383970087243419717314033198657098368710962302813389545874054335707440209241958950849875366449267123621247194457940790041771262525682442379110284385807140201559 : Int) * 1099511627776 ≤ (600440178026 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 107703798216294165234258772538611816661434232717546406004422543986018292172592668384167668319525986094215213808861738148978342825735966513475225556919116514885380415177097216 rfl
  have hBridge16 : (rup q11EdgeS004G036082TAtanPositive.hi) = N3.frac (600440178026) 1099511627776 := root129_rup_cert (600440178026 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS004G036082TAtanValue.lo = N3.frac (75055022253) (137438953472) := rfl
  have hBridge18 : q11EdgeS004G036082TAtanValue.hi = N3.frac (300220089013) (549755813888) := rfl
  have hInt19 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (600440178024 : Int) * 137438953472 = (75055022253 : Int) * 1099511627776 := rfl
  have hBridge22 : (rdn q11EdgeS004G036082TAtanPositive.lo) = q11EdgeS004G036082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (600440178026 : Int) * 549755813888 = (300220089013 : Int) * 1099511627776 := rfl
  have hBridge26 : (rup q11EdgeS004G036082TAtanPositive.hi) = q11EdgeS004G036082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS004G036082T : QI := ⟨((75055022253 : Rat) / 68719476736), ((300220089013 : Rat) / 274877906944)⟩
theorem q11EdgeS004G036082T_exact : smul 2 (atanI q11LiteralS004G036082T) = q11EdgeS004G036082T := by
  exact q11TFromAtan082_exact q11LiteralS004G036082T q11EdgeS004G036082TAtanValue q11EdgeS004G036082T q11EdgeS004G036082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS004G036082TAtanValue.lo = N3.frac (75055022253) (137438953472) := rfl
      have hBridge8 : q11EdgeS004G036082TAtanValue.hi = N3.frac (300220089013) (549755813888) := rfl
      have hBridge9 : q11EdgeS004G036082T.lo = N3.frac (75055022253) (68719476736) := rfl
      have hBridge10 : q11EdgeS004G036082T.hi = N3.frac (300220089013) (274877906944) := rfl
      have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt14 : (2 : Int) * (75055022253 : Int) * (68719476736 : Int) = (75055022253 : Int) * 1 * 137438953472 := rfl
      have hBridge15 : ((2 : Rat) * q11EdgeS004G036082TAtanValue.lo) = N3.frac (75055022253) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt18 : (75055022253 : Int) * 68719476736 = (75055022253 : Int) * 68719476736 := rfl
      have hBridge19 : ((2 : Rat) * q11EdgeS004G036082TAtanValue.lo) = q11EdgeS004G036082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt21 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt23 : (2 : Int) * (300220089013 : Int) * (274877906944 : Int) = (300220089013 : Int) * 1 * 549755813888 := rfl
      have hBridge24 : ((2 : Rat) * q11EdgeS004G036082TAtanValue.hi) = N3.frac (300220089013) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
      have hInt27 : (300220089013 : Int) * 274877906944 = (300220089013 : Int) * 274877906944 := rfl
      have hBridge28 : ((2 : Rat) * q11EdgeS004G036082TAtanValue.hi) = q11EdgeS004G036082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
