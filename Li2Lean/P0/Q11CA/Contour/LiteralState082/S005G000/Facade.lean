/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G000.Edges08_08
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

def q11EdgeS005G000082PE : List EV := [q11EdgeS005G000082P00, q11EdgeS005G000082P01, q11EdgeS005G000082P02, q11EdgeS005G000082P03, q11EdgeS005G000082P04, q11EdgeS005G000082P05, q11EdgeS005G000082P06, q11EdgeS005G000082P07, q11EdgeS005G000082P08]
def q11EdgeS005G000082FE : List EV := [q11EdgeS005G000082F00, q11EdgeS005G000082F01, q11EdgeS005G000082F02, q11EdgeS005G000082F03, q11EdgeS005G000082F04]
theorem q11EdgeS005G000082PE_exact : q11PEdges q11EdgeS005G000082X q11EdgeS005G000082Y = q11EdgeS005G000082PE := by
  change [edge (q11EdgeS005G000082X - pinnedEdge 0) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X - pinnedEdge 1) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X - pinnedEdge 2) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X - pinnedEdge 3) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X - pinnedEdge 4) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X - pinnedEdge 5) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X - pinnedEdge 6) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X - pinnedEdge 7) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X - pinnedEdge 8) q11EdgeS005G000082Y] = q11EdgeS005G000082PE
  rw [q11EdgeS005G000082P00_exact, q11EdgeS005G000082P01_exact, q11EdgeS005G000082P02_exact, q11EdgeS005G000082P03_exact, q11EdgeS005G000082P04_exact, q11EdgeS005G000082P05_exact, q11EdgeS005G000082P06_exact, q11EdgeS005G000082P07_exact, q11EdgeS005G000082P08_exact]
  rfl
theorem q11EdgeS005G000082FE_exact : q11FEdges q11EdgeS005G000082X q11EdgeS005G000082Y = q11EdgeS005G000082FE := by
  change [edge (q11EdgeS005G000082X + frequencyEdge 0) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X + frequencyEdge 1) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X + frequencyEdge 2) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X + frequencyEdge 3) q11EdgeS005G000082Y, edge (q11EdgeS005G000082X + frequencyEdge 4) q11EdgeS005G000082Y] = q11EdgeS005G000082FE
  rw [q11EdgeS005G000082F00_exact, q11EdgeS005G000082F01_exact, q11EdgeS005G000082F02_exact, q11EdgeS005G000082F03_exact, q11EdgeS005G000082F04_exact]
  rfl
def q11EdgeS005G000082W : QI := ⟨((-1059742823496914256582769064478319951752294857100557 : Rat) / 185057106133785976378490880000000000000000000000000), ((-88311901779229073970493669237648028971667284737509 : Rat) / 15421425511148831364874240000000000000000000000000)⟩
def q11EdgeS005G000082D : QI := ⟨((1853952230827381824491887562496544343776995167 : Rat) / 757993906723987359246298644480000000000000000), ((1853952239466240789962061940102216844664365143 : Rat) / 757993906723987359246298644480000000000000000)⟩
theorem q11EdgeS005G000082WCore_exact : q11WIcore q11EdgeS005G000082X q11EdgeS005G000082PE q11EdgeS005G000082FE q11EdgeS005G000082E0 q11EdgeS005G000082E2 q11LiteralS005G000082FS48 = q11EdgeS005G000082W := by
  exact q11WICore082_exact q11EdgeS005G000082X q11EdgeS005G000082PE q11EdgeS005G000082FE q11EdgeS005G000082E0 q11EdgeS005G000082E2 q11LiteralS005G000082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G000082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G000082X = (Li2Lean.P0.Q11Data.N3.frac (729906436926884815961) (459594294761086445000)) := by unfold q11EdgeS005G000082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G000082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (373682284323) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (186841142205) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G000082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (303710317937) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2372736859) (8589934592))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G000082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (120854362839) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (241708725683) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G000082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (187737996617) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (93868998311) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G000082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8859567205) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (35438268821) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G000082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (103561831083) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (103561831087) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G000082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (72776162435) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (36388081229) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G000082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (48760452321) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (24380226417) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G000082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30587292165) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (30587292169) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G000082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (475495465621) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (475495466333) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G000082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1039455130399) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2078910266411) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G000082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1763817224491) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1763817224495) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G000082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5229882941965) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5229882941973) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G000082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7140171101419) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1785042775357) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G000082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (536957284333) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (268478642169) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G000082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-40657650829) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-20328825411) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G000082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11217588655) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-11217588575) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G000082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0019 : q11EdgeGlobals082L11 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L11 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0020 : q11EdgeGlobals082L2 = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082L2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0021 : q11EdgeGlobals082MLC = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeGlobals082MLC Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0022 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0023 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0024 : (2 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2)
      have hN3W0025 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0026 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0027 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0028 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0029 : ((1 : Int) * (1)) * (2) = (1) * (1) * (2) := by decide +kernel
      have hN3W0030 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (2) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := Li2Lean.P0.Q11Data.N3.div hN3W0025 hN3W0028 hN3W0026 hN3W0027 hN3W0029
      have hN3W0031 : ((1 : Rat) / (2 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [hN3W0023, hN3W0024]; exact hN3W0030
      have hN3W0032 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((373682284323 : Int) * (1099511627776) - (30587292169) * (1099511627776)) * (549755813888) = (171547496077) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (373682284323) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (30587292169) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (171547496077) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((186841142205 : Int) * (1099511627776) - (30587292165) * (549755813888)) * (1099511627776) = (343094992245) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (186841142205) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (30587292165) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (343094992245) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (171547496077) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (343094992245) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((536957284333 : Int) * (549755813888) - (-20328825411) * (1099511627776)) * (1099511627776) = (577614935155) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (536957284333) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-20328825411) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (577614935155) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((268478642169 : Int) * (1099511627776) - (-40657650829) * (549755813888)) * (1099511627776) = (577614935167) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (268478642169) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-40657650829) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (577614935167) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082E0.g q11EdgeS005G000082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (577614935155) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (577614935167) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((171547496077 : Int) * (1099511627776) + (577614935155) * (549755813888)) * (1099511627776) = (920709927309) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (171547496077) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (577614935155) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (920709927309) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((343094992245 : Int) * (1099511627776) + (577614935167) * (1099511627776)) * (274877906944) = (230177481853) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (343094992245) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (577614935167) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (230177481853) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082E0.g q11EdgeS005G000082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (920709927309) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (230177481853) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (240959773611700490076160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((729906436926884815961 : Int) * (1257187716482548928405104471)) * (240959773611700490076160000000000000000000000000) = (917629406686023949748146178408218378855813261631) * (459594294761086445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (729906436926884815961) (459594294761086445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (917629406686023949748146178408218378855813261631) (240959773611700490076160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (459594294761086445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (30119971701462561259520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((729906436926884815961 : Int) * (157148464642155793327314923)) * (30119971701462561259520000000000000000000000000) = (114703675895486476192691305117022672239143886003) * (459594294761086445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (729906436926884815961) (459594294761086445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (114703675895486476192691305117022672239143886003) (30119971701462561259520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (459594294761086445000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (459594294761086445000) ≤ (729906436926884815961) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (729906436926884815961) (459594294761086445000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (917629406686023949748146178408218378855813261631) (240959773611700490076160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (114703675895486476192691305117022672239143886003) (30119971701462561259520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
      have hN3W0080 : (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1) (2)), (Li2Lean.P0.Q11Data.N3.frac (1) (2))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031]; rfl
      have hN3W0081 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0082 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0083 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0084 : ((1 : Int) * (693147180559945309417)) * (2000000000000000000000) = (693147180559945309417) * (2) * (1000000000000000000000) := by decide +kernel
      have hN3W0085 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0081  hN3W0082 hN3W0083 hN3W0084
      have hN3W0086 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0087 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0088 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0089 : ((1 : Int) * (346573590279972654709)) * (1000000000000000000000) = (346573590279972654709) * (2) * (500000000000000000000) := by decide +kernel
      have hN3W0090 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) * (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (500000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0086  hN3W0087 hN3W0088 hN3W0089
      have hN3W0091 : (0 : Int) < 1 := by decide +kernel
      have hN3W0092 : (0 : Int) < (2) := by decide +kernel
      have hN3W0093 : (0 : Int) * (2) ≤ (1) * 1 := by decide +kernel
      have hN3W0094 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (1) (2)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0091 hN3W0092 hN3W0093
      have hN3W0095 : (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0031, hN3W0020]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0094]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0085, hN3W0090]
      have hN3W0096 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0097 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0098 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0099 : ((1 : Int) * (2000000000000000000000) + (693147180559945309417) * (2)) * (2000000000000000000000) = (1693147180559945309417) * (2) * (2000000000000000000000) := by decide +kernel
      have hN3W0100 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0096  hN3W0097 hN3W0098 hN3W0099
      have hN3W0101 : (2 : Int) ≠ 0 := by decide +kernel
      have hN3W0102 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0104 : ((1 : Int) * (1000000000000000000000) + (346573590279972654709) * (2)) * (1000000000000000000000) = (846573590279972654709) * (2) * (1000000000000000000000) := by decide +kernel
      have hN3W0105 : (Li2Lean.P0.Q11Data.N3.frac (1) (2)) + (Li2Lean.P0.Q11Data.N3.frac (346573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0101  hN3W0102 hN3W0103 hN3W0104
      have hN3W0106 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0080, hN3W0095]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0100, hN3W0105]
      have hN3W0107 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((475495465621 : Int) * (549755813888) - (268478642169) * (549755813888)) * (137438953472) = (51754205863) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (475495465621) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (268478642169) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (51754205863) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((475495466333 : Int) * (1099511627776) - (536957284333) * (549755813888)) * (1099511627776) = (414033648333) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (475495466333) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (536957284333) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (414033648333) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (51754205863) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (414033648333) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (240959773611700490076160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (240959773611700490076160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((917629406686023949748146178408218378855813261631 : Int) * (137438953472) + (51754205863) * (240959773611700490076160000000000000000000000000)) * (240959773611700490076160000000000000000000000000) = (1008365558360392122493159709272933955027688261631) * (240959773611700490076160000000000000000000000000) * (137438953472) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (917629406686023949748146178408218378855813261631) (240959773611700490076160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (51754205863) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1008365558360392122493159709272933955027688261631) (240959773611700490076160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (30119971701462561259520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (7529992925365640314880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((114703675895486476192691305117022672239143886003 : Int) * (1099511627776) + (414033648333) * (30119971701462561259520000000000000000000000000)) * (7529992925365640314880000000000000000000000000) = (31511423723482114755895477435815254584749350407) * (30119971701462561259520000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (114703675895486476192691305117022672239143886003) (30119971701462561259520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (414033648333) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (31511423723482114755895477435815254584749350407) (7529992925365640314880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1008365558360392122493159709272933955027688261631) (240959773611700490076160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (31511423723482114755895477435815254584749350407) (7529992925365640314880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (240959773611700490076160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (240959773611700490076160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((1008365558360392122493159709272933955027688261631 : Int) * (2000000000000000000000) + (1693147180559945309417) * (240959773611700490076160000000000000000000000000)) * (240959773611700490076160000000000000000000000000) = (1212355739019898819877720805150946929575287621631) * (240959773611700490076160000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (1008365558360392122493159709272933955027688261631) (240959773611700490076160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1212355739019898819877720805150946929575287621631) (240959773611700490076160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (7529992925365640314880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (7529992925365640314880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((31511423723482114755895477435815254584749350407 : Int) * (1000000000000000000000) + (846573590279972654709) * (7529992925365640314880000000000000000000000000)) * (7529992925365640314880000000000000000000000000) = (37886116869091699049166776678465842859519270407) * (7529992925365640314880000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (31511423723482114755895477435815254584749350407) (7529992925365640314880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (37886116869091699049166776678465842859519270407) (7529992925365640314880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1212355739019898819877720805150946929575287621631) (240959773611700490076160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (37886116869091699049166776678465842859519270407) (7529992925365640314880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
      have hN3W0140 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 0 0 = (28 : Nat) := by decide +kernel
      have hN3W0141 : (28 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (28) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (28)
      have hN3W0142 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0143 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0144 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0145 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0146 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0147 : ((28 : Int) * (1)) * (750000000000) = (7) * (1) * (3000000000000) := by decide +kernel
      have hN3W0148 : (Li2Lean.P0.Q11Data.N3.frac (28) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0143 hN3W0146 hN3W0144 hN3W0145 hN3W0147
      have hN3W0149 : ((28 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) := by rw [hN3W0141, hN3W0142]; exact hN3W0148
      have hN3W0150 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0151 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0152 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0153 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0154 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0155 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0156 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0157 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0152 hN3W0155 hN3W0153 hN3W0154 hN3W0156
      have hN3W0158 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0150, hN3W0151]; exact hN3W0157
      have hN3W0159 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0160 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0161 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0162 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0163 : ((7 : Int) * (8)) * (93750000000) = (7) * (750000000000) * (1) := by decide +kernel
      have hN3W0164 : (Li2Lean.P0.Q11Data.N3.frac (7) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0159 hN3W0162 hN3W0160 hN3W0161 hN3W0163
      have hN3W0165 : (Li2Lean.P0.Q11Data.q11RhoPQ 0) = (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0140]; change ((28 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0149, hN3W0158]; exact hN3W0164
      have hN3W0166 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((373682284323 : Int) * (8589934592) - (2372736859) * (1099511627776)) * (1099511627776) = (69971966371) * (1099511627776) * (8589934592) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (373682284323) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2372736859) (8589934592)) = (Li2Lean.P0.Q11Data.N3.frac (69971966371) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((186841142205 : Int) * (1099511627776) - (303710317937) * (549755813888)) * (1099511627776) = (69971966473) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (186841142205) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (303710317937) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (69971966473) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (69971966371) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (69971966473) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (69971966371)) * (103079215104000000000000) = (489803764597) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (69971966371) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (69971966473)) * (103079215104000000000000) = (489803765311) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (69971966473) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
      have hN3W0192 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 1 0 = (0 : Nat) := by decide +kernel
      have hN3W0193 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0194 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0195 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0196 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0197 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0198 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0199 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := by decide +kernel
      have hN3W0200 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0195 hN3W0198 hN3W0196 hN3W0197 hN3W0199
      have hN3W0201 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0193, hN3W0194]; exact hN3W0200
      have hN3W0202 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0203 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0204 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0205 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0206 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0207 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0208 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0209 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0204 hN3W0207 hN3W0205 hN3W0206 hN3W0208
      have hN3W0210 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0202, hN3W0203]; exact hN3W0209
      have hN3W0211 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0212 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0213 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0214 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0215 : ((0 : Int) * (8)) * (1) = (0) * (1) * (1) := by decide +kernel
      have hN3W0216 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0211 hN3W0214 hN3W0212 hN3W0213 hN3W0215
      have hN3W0217 : (Li2Lean.P0.Q11Data.q11RhoPQ 1) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0192]; change ((0 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0201, hN3W0210]; exact hN3W0216
      have hN3W0218 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((303710317937 : Int) * (1099511627776) - (241708725683) * (1099511627776)) * (549755813888) = (31000796127) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (303710317937) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (241708725683) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (31000796127) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((2372736859 : Int) * (549755813888) - (120854362839) * (8589934592)) * (549755813888) = (31000796137) * (8589934592) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (2372736859) (8589934592)) - (Li2Lean.P0.Q11Data.N3.frac (120854362839) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (31000796137) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31000796127) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (31000796137) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (31000796127)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (31000796127) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (31000796137)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (31000796137) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
      have hN3W0244 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 2 0 = (107702656325 : Nat) := by decide +kernel
      have hN3W0245 : (107702656325 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (107702656325)
      have hN3W0246 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0247 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0248 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0249 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0250 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0251 : ((107702656325 : Int) * (1)) * (120000000000) = (4308106253) * (1) * (3000000000000) := by decide +kernel
      have hN3W0252 : (Li2Lean.P0.Q11Data.N3.frac (107702656325) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0247 hN3W0250 hN3W0248 hN3W0249 hN3W0251
      have hN3W0253 : ((107702656325 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) := by rw [hN3W0245, hN3W0246]; exact hN3W0252
      have hN3W0254 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0255 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0256 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0257 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0258 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0259 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0260 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0261 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0256 hN3W0259 hN3W0257 hN3W0258 hN3W0260
      have hN3W0262 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0254, hN3W0255]; exact hN3W0261
      have hN3W0263 : (120000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0264 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0265 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0266 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0267 : ((4308106253 : Int) * (8)) * (15000000000) = (4308106253) * (120000000000) * (1) := by decide +kernel
      have hN3W0268 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (120000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0263 hN3W0266 hN3W0264 hN3W0265 hN3W0267
      have hN3W0269 : (Li2Lean.P0.Q11Data.q11RhoPQ 2) = (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0244]; change ((107702656325 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0253, hN3W0262]; exact hN3W0268
      have hN3W0270 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((120854362839 : Int) * (549755813888) - (93868998311) * (549755813888)) * (34359738368) = (1686585283) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (120854362839) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (93868998311) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1686585283) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((241708725683 : Int) * (1099511627776) - (187737996617) * (1099511627776)) * (549755813888) = (26985364533) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (241708725683) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (187737996617) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26985364533) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1686585283) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (26985364533) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (1686585283)) * (515396075520000000000) = (7265988603910074599) * (15000000000) * (34359738368) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1686585283) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (7265988603910074599) (515396075520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (26985364533)) * (2748779069440000000000) = (38751939228033908283) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (26985364533) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (38751939228033908283) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7265988603910074599) (515396075520000000000)), (Li2Lean.P0.Q11Data.N3.frac (38751939228033908283) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
      have hN3W0296 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 3 0 = (206939134529 : Nat) := by decide +kernel
      have hN3W0297 : (206939134529 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (206939134529)
      have hN3W0298 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0299 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0300 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0301 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0302 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0303 : ((206939134529 : Int) * (1)) * (3000000000000) = (206939134529) * (1) * (3000000000000) := by decide +kernel
      have hN3W0304 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0299 hN3W0302 hN3W0300 hN3W0301 hN3W0303
      have hN3W0305 : ((206939134529 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) := by rw [hN3W0297, hN3W0298]; exact hN3W0304
      have hN3W0306 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0307 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0308 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0309 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0310 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0311 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0312 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0313 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0308 hN3W0311 hN3W0309 hN3W0310 hN3W0312
      have hN3W0314 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0306, hN3W0307]; exact hN3W0313
      have hN3W0315 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0316 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0317 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0318 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0319 : ((206939134529 : Int) * (8)) * (375000000000) = (206939134529) * (3000000000000) * (1) := by decide +kernel
      have hN3W0320 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (3000000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0315 hN3W0318 hN3W0316 hN3W0317 hN3W0319
      have hN3W0321 : (Li2Lean.P0.Q11Data.q11RhoPQ 3) = (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0296]; change ((206939134529 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0305, hN3W0314]; exact hN3W0320
      have hN3W0322 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((187737996617 : Int) * (274877906944) - (35438268821) * (1099511627776)) * (1099511627776) = (45984921333) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (187737996617) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (35438268821) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (45984921333) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((93868998311 : Int) * (68719476736) - (8859567205) * (549755813888)) * (549755813888) = (22992460671) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (93868998311) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (8859567205) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (22992460671) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (45984921333) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (22992460671) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (45984921333)) * (137438953472000000000000) = (3172026607345056335719) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (45984921333) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3172026607345056335719) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (22992460671)) * (68719476736000000000000) = (1586013303982936869653) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (22992460671) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1586013303982936869653) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3172026607345056335719) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1586013303982936869653) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
      have hN3W0348 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 4 0 = (260854191850 : Nat) := by decide +kernel
      have hN3W0349 : (260854191850 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (260854191850)
      have hN3W0350 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0351 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0352 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0353 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0354 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0355 : ((260854191850 : Int) * (1)) * (60000000000) = (5217083837) * (1) * (3000000000000) := by decide +kernel
      have hN3W0356 : (Li2Lean.P0.Q11Data.N3.frac (260854191850) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0351 hN3W0354 hN3W0352 hN3W0353 hN3W0355
      have hN3W0357 : ((260854191850 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) := by rw [hN3W0349, hN3W0350]; exact hN3W0356
      have hN3W0358 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0359 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0360 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0361 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0362 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0363 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0364 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0365 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0360 hN3W0363 hN3W0361 hN3W0362 hN3W0364
      have hN3W0366 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0358, hN3W0359]; exact hN3W0365
      have hN3W0367 : (60000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0368 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0369 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0370 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0371 : ((5217083837 : Int) * (8)) * (7500000000) = (5217083837) * (60000000000) * (1) := by decide +kernel
      have hN3W0372 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (60000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0367 hN3W0370 hN3W0368 hN3W0369 hN3W0371
      have hN3W0373 : (Li2Lean.P0.Q11Data.q11RhoPQ 4) = (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0348]; change ((260854191850 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0357, hN3W0366]; exact hN3W0372
      have hN3W0374 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((8859567205 : Int) * (1099511627776) - (103561831087) * (68719476736)) * (1099511627776) = (38191244193) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (8859567205) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (103561831087) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (38191244193) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((35438268821 : Int) * (1099511627776) - (103561831083) * (274877906944)) * (1099511627776) = (38191244201) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (35438268821) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (103561831083) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (38191244201) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (38191244193) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (38191244201) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (38191244193)) * (2748779069440000000000) = (66415640931406802847) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (38191244193) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (66415640931406802847) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (38191244201)) * (8246337208320000000000) = (199246922835957079237) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (38191244201) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (199246922835957079237) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (66415640931406802847) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (199246922835957079237) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
      have hN3W0400 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 5 0 = (321658806124 : Nat) := by decide +kernel
      have hN3W0401 : (321658806124 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (321658806124)
      have hN3W0402 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0403 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0404 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0405 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0406 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0407 : ((321658806124 : Int) * (1)) * (750000000000) = (80414701531) * (1) * (3000000000000) := by decide +kernel
      have hN3W0408 : (Li2Lean.P0.Q11Data.N3.frac (321658806124) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0403 hN3W0406 hN3W0404 hN3W0405 hN3W0407
      have hN3W0409 : ((321658806124 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) := by rw [hN3W0401, hN3W0402]; exact hN3W0408
      have hN3W0410 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0411 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0412 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0413 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0414 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0415 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0416 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0417 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0412 hN3W0415 hN3W0413 hN3W0414 hN3W0416
      have hN3W0418 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0410, hN3W0411]; exact hN3W0417
      have hN3W0419 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0420 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0421 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0422 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0423 : ((80414701531 : Int) * (8)) * (93750000000) = (80414701531) * (750000000000) * (1) := by decide +kernel
      have hN3W0424 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0419 hN3W0422 hN3W0420 hN3W0421 hN3W0423
      have hN3W0425 : (Li2Lean.P0.Q11Data.q11RhoPQ 5) = (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0400]; change ((321658806124 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0409, hN3W0418]; exact hN3W0424
      have hN3W0426 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((103561831083 : Int) * (549755813888) - (36388081229) * (1099511627776)) * (1099511627776) = (30785668625) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (103561831083) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (36388081229) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (30785668625) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((103561831087 : Int) * (1099511627776) - (72776162435) * (1099511627776)) * (274877906944) = (7696417163) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (103561831087) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (72776162435) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (7696417163) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30785668625) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (7696417163) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (30785668625)) * (824633720832000000000) = (19804962831293169319) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (30785668625) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (19804962831293169319) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (7696417163)) * (25769803776000000000000) = (618905089020710776553) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (7696417163) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (618905089020710776553) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19804962831293169319) (824633720832000000000)), (Li2Lean.P0.Q11Data.N3.frac (618905089020710776553) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
      have hN3W0452 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 6 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0453 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0454 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0455 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0456 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0457 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0458 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0459 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := by decide +kernel
      have hN3W0460 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0455 hN3W0458 hN3W0456 hN3W0457 hN3W0459
      have hN3W0461 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0453, hN3W0454]; exact hN3W0460
      have hN3W0462 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0463 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0464 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0465 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0466 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0467 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0468 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0469 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0464 hN3W0467 hN3W0465 hN3W0466 hN3W0468
      have hN3W0470 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0462, hN3W0463]; exact hN3W0469
      have hN3W0471 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0472 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0473 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0474 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0475 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := by decide +kernel
      have hN3W0476 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0471 hN3W0474 hN3W0472 hN3W0473 hN3W0475
      have hN3W0477 : (Li2Lean.P0.Q11Data.q11RhoPQ 6) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0452]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0461, hN3W0470]; exact hN3W0476
      have hN3W0478 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((72776162435 : Int) * (549755813888) - (24380226417) * (1099511627776)) * (1099511627776) = (24015709601) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (72776162435) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24380226417) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (24015709601) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((36388081229 : Int) * (1099511627776) - (48760452321) * (549755813888)) * (1099511627776) = (24015710137) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (36388081229) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (48760452321) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (24015710137) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24015709601) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (24015710137) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (24015709601)) * (103079215104000000000000) = (2251472775069734290399) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (24015709601) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2251472775069734290399) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (24015710137)) * (103079215104000000000000) = (2251472825319734289863) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (24015710137) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2251472825319734289863) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2251472775069734290399) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2251472825319734289863) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
      have hN3W0504 : Li2Lean.P0.Q11Data.pinnedMassUnits.getD 7 0 = (374999999996 : Nat) := by decide +kernel
      have hN3W0505 : (374999999996 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (374999999996)
      have hN3W0506 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0507 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0508 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0509 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0510 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0511 : ((374999999996 : Int) * (1)) * (750000000000) = (93749999999) * (1) * (3000000000000) := by decide +kernel
      have hN3W0512 : (Li2Lean.P0.Q11Data.N3.frac (374999999996) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0507 hN3W0510 hN3W0508 hN3W0509 hN3W0511
      have hN3W0513 : ((374999999996 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) := by rw [hN3W0505, hN3W0506]; exact hN3W0512
      have hN3W0514 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0515 : (8 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (8) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (8)
      have hN3W0516 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0517 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0518 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0519 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0520 : ((1 : Int) * (1)) * (8) = (1) * (1) * (8) := by decide +kernel
      have hN3W0521 : (Li2Lean.P0.Q11Data.N3.frac (1) (1)) / (Li2Lean.P0.Q11Data.N3.frac (8) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := Li2Lean.P0.Q11Data.N3.div hN3W0516 hN3W0519 hN3W0517 hN3W0518 hN3W0520
      have hN3W0522 : ((1 : Rat) / (8 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (1) (8)) := by rw [hN3W0514, hN3W0515]; exact hN3W0521
      have hN3W0523 : (750000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0524 : (8 : Int) ≠ 0 := by decide +kernel
      have hN3W0525 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0526 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0527 : ((93749999999 : Int) * (8)) * (93750000000) = (93749999999) * (750000000000) * (1) := by decide +kernel
      have hN3W0528 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (750000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (8)) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0523 hN3W0526 hN3W0524 hN3W0525 hN3W0527
      have hN3W0529 : (Li2Lean.P0.Q11Data.q11RhoPQ 7) = (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoPQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0504]; change ((374999999996 : Rat) / (3000000000000 : Rat)) / ((1 : Rat) / (8 : Rat)) = _; rw [hN3W0513, hN3W0522]; exact hN3W0528
      have hN3W0530 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((48760452321 : Int) * (1099511627776) - (30587292169) * (1099511627776)) * (137438953472) = (2271645019) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (48760452321) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (30587292169) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2271645019) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((24380226417 : Int) * (1099511627776) - (30587292165) * (549755813888)) * (1099511627776) = (18173160669) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (24380226417) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (30587292165) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (18173160669) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2271645019) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (18173160669) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (2271645019)) * (12884901888000000000000) = (212966720528978354981) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2271645019) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (212966720528978354981) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (18173160669)) * (34359738368000000000000) = (567911270900192279777) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18173160669) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (567911270900192279777) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (212966720528978354981) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (567911270900192279777) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
      have hN3W0556 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 0 0 = (2334546252656 : Nat) := by decide +kernel
      have hN3W0557 : (2334546252656 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (2334546252656)
      have hN3W0558 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0559 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0560 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0561 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0562 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0563 : ((2334546252656 : Int) * (1)) * (187500000000) = (145909140791) * (1) * (3000000000000) := by decide +kernel
      have hN3W0564 : (Li2Lean.P0.Q11Data.N3.frac (2334546252656) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0559 hN3W0562 hN3W0560 hN3W0561 hN3W0563
      have hN3W0565 : ((2334546252656 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [hN3W0557, hN3W0558]; exact hN3W0564
      have hN3W0566 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0567 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0568 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0569 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0570 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0571 : ((145909140791 : Int) * (1)) * (187500000000) = (145909140791) * (187500000000) * (1) := by decide +kernel
      have hN3W0572 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0567 hN3W0570 hN3W0568 hN3W0569 hN3W0571
      have hN3W0573 : (Li2Lean.P0.Q11Data.q11RhoFQ 0) = (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0556]; change ((2334546252656 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0565, hN3W0566]; exact hN3W0572
      have hN3W0574 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((1039455130399 : Int) * (549755813888) - (475495466333) * (549755813888)) * (274877906944) = (281979832033) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1039455130399) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (475495466333) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (281979832033) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((2078910266411 : Int) * (549755813888) - (475495465621) * (1099511627776)) * (1099511627776) = (1127919335169) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (2078910266411) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (475495465621) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1127919335169) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (281979832033) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (1127919335169) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (281979832033)) * (51539607552000000000000) = (41143435012325528758103) * (187500000000) * (274877906944) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (281979832033) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (41143435012325528758103) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (1127919335169)) * (68719476736000000000000) = (54857913692021579592893) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1127919335169) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (54857913692021579592893) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (41143435012325528758103) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (54857913692021579592893) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
      have hN3W0600 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 1 0 = (652078675810 : Nat) := by decide +kernel
      have hN3W0601 : (652078675810 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (652078675810)
      have hN3W0602 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0603 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0604 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0605 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0606 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0607 : ((652078675810 : Int) * (1)) * (300000000000) = (65207867581) * (1) * (3000000000000) := by decide +kernel
      have hN3W0608 : (Li2Lean.P0.Q11Data.N3.frac (652078675810) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0603 hN3W0606 hN3W0604 hN3W0605 hN3W0607
      have hN3W0609 : ((652078675810 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [hN3W0601, hN3W0602]; exact hN3W0608
      have hN3W0610 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0611 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0612 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0613 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0614 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0615 : ((65207867581 : Int) * (1)) * (300000000000) = (65207867581) * (300000000000) * (1) := by decide +kernel
      have hN3W0616 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0611 hN3W0614 hN3W0612 hN3W0613 hN3W0615
      have hN3W0617 : (Li2Lean.P0.Q11Data.q11RhoFQ 1) = (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0600]; change ((652078675810 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0609, hN3W0610]; exact hN3W0616
      have hN3W0618 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((1763817224491 : Int) * (1099511627776) - (2078910266411) * (549755813888)) * (1099511627776) = (1448724182571) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1763817224491) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2078910266411) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1448724182571) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((1763817224495 : Int) * (549755813888) - (1039455130399) * (549755813888)) * (34359738368) = (45272630881) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (1763817224495) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1039455130399) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (45272630881) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1448724182571) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (45272630881) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (1448724182571)) * (109951162777600000000000) = (31489404886160745376917) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1448724182571) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (31489404886160745376917) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (45272630881)) * (10307921510400000000000) = (2952131719531739368861) * (300000000000) * (34359738368) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (45272630881) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (2952131719531739368861) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31489404886160745376917) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (2952131719531739368861) (10307921510400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
      have hN3W0644 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 2 0 = (13375071534 : Nat) := by decide +kernel
      have hN3W0645 : (13375071534 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (13375071534)
      have hN3W0646 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0647 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0648 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0649 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0650 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0651 : ((13375071534 : Int) * (1)) * (500000000000) = (2229178589) * (1) * (3000000000000) := by decide +kernel
      have hN3W0652 : (Li2Lean.P0.Q11Data.N3.frac (13375071534) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0647 hN3W0650 hN3W0648 hN3W0649 hN3W0651
      have hN3W0653 : ((13375071534 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [hN3W0645, hN3W0646]; exact hN3W0652
      have hN3W0654 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0655 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0656 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0657 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0658 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0659 : ((2229178589 : Int) * (1)) * (500000000000) = (2229178589) * (500000000000) * (1) := by decide +kernel
      have hN3W0660 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := Li2Lean.P0.Q11Data.N3.div hN3W0655 hN3W0658 hN3W0656 hN3W0657 hN3W0659
      have hN3W0661 : (Li2Lean.P0.Q11Data.q11RhoFQ 2) = (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0644]; change ((13375071534 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0653, hN3W0654]; exact hN3W0660
      have hN3W0662 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((5229882941965 : Int) * (549755813888) - (1763817224495) * (1099511627776)) * (1099511627776) = (1702248492975) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (5229882941965) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1763817224495) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1702248492975) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((5229882941973 : Int) * (549755813888) - (1763817224491) * (1099511627776)) * (1099511627776) = (1702248492991) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (5229882941973) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1763817224491) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1702248492991) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F03.g q11EdgeS005G000082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1702248492975) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1702248492991) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (21990232555520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1702248492975)) * (21990232555520000000000) = (151784635747895476491) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1702248492975) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (151784635747895476491) (21990232555520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1702248492991)) * (549755813888000000000000) = (3794615893733053769699) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1702248492991) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3794615893733053769699) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F03.g q11EdgeS005G000082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (151784635747895476491) (21990232555520000000000)), (Li2Lean.P0.Q11Data.N3.frac (3794615893733053769699) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
      have hN3W0688 : Li2Lean.P0.Q11Data.frequencyMassUnits.getD 3 0 = (0 : Nat) := by decide +kernel
      have hN3W0689 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0690 : (3000000000000 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (3000000000000)
      have hN3W0691 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0692 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0693 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0694 : (3000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0695 : ((0 : Int) * (1)) * (1) = (0) * (1) * (3000000000000) := by decide +kernel
      have hN3W0696 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (3000000000000) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0691 hN3W0694 hN3W0692 hN3W0693 hN3W0695
      have hN3W0697 : ((0 : Rat) / (3000000000000 : Rat)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [hN3W0689, hN3W0690]; exact hN3W0696
      have hN3W0698 : (1 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (1) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (1)
      have hN3W0699 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0700 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0701 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0702 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0703 : ((0 : Int) * (1)) * (1) = (0) * (1) * (1) := by decide +kernel
      have hN3W0704 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) / (Li2Lean.P0.Q11Data.N3.frac (1) (1)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.div hN3W0699 hN3W0702 hN3W0700 hN3W0701 hN3W0703
      have hN3W0705 : (Li2Lean.P0.Q11Data.q11RhoFQ 3) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by unfold Li2Lean.P0.Q11Data.q11RhoFQ Li2Lean.P0.Q11Data.q11DensityQ; rw [hN3W0688]; change ((0 : Rat) / (3000000000000 : Rat)) / (1 : Rat) = _; rw [hN3W0697, hN3W0698]; exact hN3W0704
      have hN3W0706 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((7140171101419 : Int) * (1099511627776) - (5229882941973) * (1099511627776)) * (549755813888) = (955144079723) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (7140171101419) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5229882941973) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (955144079723) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((1785042775357 : Int) * (1099511627776) - (5229882941965) * (274877906944)) * (1099511627776) = (1910288159463) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (1785042775357) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (5229882941965) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1910288159463) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F04.g q11EdgeS005G000082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (955144079723) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1910288159463) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (955144079723)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (955144079723) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1910288159463)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1910288159463) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F04.g q11EdgeS005G000082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (7529992925365640314880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (30119971701462561259520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((920709927309 : Int) * (7529992925365640314880000000000000000000000000) - (37886116869091699049166776678465842859519270407) * (1099511627776)) * (30119971701462561259520000000000000000000000000) = (-126322581454209662361243206437142847603848566003) * (1099511627776) * (7529992925365640314880000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (920709927309) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (37886116869091699049166776678465842859519270407) (7529992925365640314880000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-126322581454209662361243206437142847603848566003) (30119971701462561259520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (240959773611700490076160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (240959773611700490076160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((230177481853 : Int) * (240959773611700490076160000000000000000000000000) - (1212355739019898819877720805150946929575287621631) * (274877906944)) * (240959773611700490076160000000000000000000000000) = (-1010580650820069130537984281360587432504975121631) * (274877906944) * (240959773611700490076160000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (230177481853) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1212355739019898819877720805150946929575287621631) (240959773611700490076160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1010580650820069130537984281360587432504975121631) (240959773611700490076160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082E0.g q11EdgeS005G000082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-126322581454209662361243206437142847603848566003) (30119971701462561259520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1010580650820069130537984281360587432504975121631) (240959773611700490076160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (489803764597) * (1)) * (103079215104000000000000) = (489803764597) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (103079215104000000000000) + (489803765311) * (1)) * (103079215104000000000000) = (489803765311) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((489803764597 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (489803764597) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((489803765311 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (489803765311) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((489803764597 : Int) * (515396075520000000000) + (7265988603910074599) * (103079215104000000000000)) * (103079215104000000000000) = (1453197721271818684397) * (103079215104000000000000) * (515396075520000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (489803764597) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (7265988603910074599) (515396075520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1453197721271818684397) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((489803765311 : Int) * (2748779069440000000000) + (38751939228033908283) * (103079215104000000000000)) * (206158430208000000000000) = (2906395443082150651847) * (103079215104000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (489803765311) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (38751939228033908283) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2906395443082150651847) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1453197721271818684397) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2906395443082150651847) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((1453197721271818684397 : Int) * (137438953472000000000000) + (3172026607345056335719) * (103079215104000000000000)) * (82463372083200000000000) = (3065774141424488748949) * (103079215104000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (1453197721271818684397) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3172026607345056335719) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3065774141424488748949) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((2906395443082150651847 : Int) * (68719476736000000000000) + (1586013303982936869653) * (206158430208000000000000)) * (103079215104000000000000) = (3832217677515480630403) * (206158430208000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (2906395443082150651847) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1586013303982936869653) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3832217677515480630403) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3065774141424488748949) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (3832217677515480630403) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((3065774141424488748949 : Int) * (2748779069440000000000) + (66415640931406802847) * (82463372083200000000000)) * (82463372083200000000000) = (5058243369366692834359) * (82463372083200000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (3065774141424488748949) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (66415640931406802847) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5058243369366692834359) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((3832217677515480630403 : Int) * (8246337208320000000000) + (199246922835957079237) * (103079215104000000000000)) * (68719476736000000000000) = (4215202808643296080577) * (103079215104000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (3832217677515480630403) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (199246922835957079237) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4215202808643296080577) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5058243369366692834359) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (4215202808643296080577) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((5058243369366692834359 : Int) * (824633720832000000000) + (19804962831293169319) * (82463372083200000000000)) * (82463372083200000000000) = (7038739652496009766259) * (82463372083200000000000) * (824633720832000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (5058243369366692834359) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (19804962831293169319) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (7038739652496009766259) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((4215202808643296080577 : Int) * (25769803776000000000000) + (618905089020710776553) * (68719476736000000000000)) * (41231686041600000000000) = (3519369827619114890831) * (68719476736000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (4215202808643296080577) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (618905089020710776553) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3519369827619114890831) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7038739652496009766259) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (3519369827619114890831) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((7038739652496009766259 : Int) * (103079215104000000000000) + (2251472775069734290399) * (82463372083200000000000)) * (412316860416000000000000) = (44199589362758985992891) * (82463372083200000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (7038739652496009766259) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2251472775069734290399) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (44199589362758985992891) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((3519369827619114890831 : Int) * (103079215104000000000000) + (2251472825319734289863) * (41231686041600000000000)) * (206158430208000000000000) = (22099794788735043033881) * (41231686041600000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (3519369827619114890831) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2251472825319734289863) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (22099794788735043033881) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (44199589362758985992891) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (22099794788735043033881) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((44199589362758985992891 : Int) * (12884901888000000000000) + (212966720528978354981) * (412316860416000000000000)) * (137438953472000000000000) = (17004841473228764450761) * (412316860416000000000000) * (12884901888000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (44199589362758985992891) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (212966720528978354981) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17004841473228764450761) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((22099794788735043033881 : Int) * (34359738368000000000000) + (567911270900192279777) * (206158430208000000000000)) * (206158430208000000000000) = (25507262414136196712543) * (206158430208000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (22099794788735043033881) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (567911270900192279777) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (25507262414136196712543) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17004841473228764450761) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25507262414136196712543) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (17004841473228764450761)) * (68719476736000000000000) = (17004841473228764450761) * (1) * (137438953472000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17004841473228764450761) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17004841473228764450761) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (25507262414136196712543)) * (103079215104000000000000) = (25507262414136196712543) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (25507262414136196712543) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (25507262414136196712543) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17004841473228764450761) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25507262414136196712543) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (30119971701462561259520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (11566069133361623523655680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-126322581454209662361243206437142847603848566003 : Int) * (103079215104000000000000) - (25507262414136196712543) * (30119971701462561259520000000000000000000000000)) * (11566069133361623523655680000000000000000000000000) = (-51369929940650614990370554536367745760062175517027) * (30119971701462561259520000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-126322581454209662361243206437142847603848566003) (30119971701462561259520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (25507262414136196712543) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-51369929940650614990370554536367745760062175517027) (11566069133361623523655680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (240959773611700490076160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (7710712755574415682437120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-1010580650820069130537984281360587432504975121631 : Int) * (68719476736000000000000) - (17004841473228764450761) * (240959773611700490076160000000000000000000000000)) * (7710712755574415682437120000000000000000000000000) = (-34246619919116393877139335520459224362289330845317) * (240959773611700490076160000000000000000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-1010580650820069130537984281360587432504975121631) (240959773611700490076160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17004841473228764450761) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-34246619919116393877139335520459224362289330845317) (7710712755574415682437120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082E0.g q11EdgeS005G000082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-51369929940650614990370554536367745760062175517027) (11566069133361623523655680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-34246619919116393877139335520459224362289330845317) (7710712755574415682437120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (51539607552000000000000) + (41143435012325528758103) * (1)) * (51539607552000000000000) = (41143435012325528758103) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (41143435012325528758103) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41143435012325528758103) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (68719476736000000000000) + (54857913692021579592893) * (1)) * (68719476736000000000000) = (54857913692021579592893) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (54857913692021579592893) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (54857913692021579592893) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (41143435012325528758103) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (54857913692021579592893) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((41143435012325528758103 : Int) * (109951162777600000000000) + (31489404886160745376917) * (51539607552000000000000)) * (1649267441664000000000000) = (1788930993686828100913051) * (51539607552000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (41143435012325528758103) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (31489404886160745376917) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1788930993686828100913051) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((54857913692021579592893 : Int) * (10307921510400000000000) + (2952131719531739368861) * (68719476736000000000000)) * (206158430208000000000000) = (223616375466699526155899) * (68719476736000000000000) * (10307921510400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (54857913692021579592893) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2952131719531739368861) (10307921510400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (223616375466699526155899) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1788930993686828100913051) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (223616375466699526155899) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (21990232555520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((1788930993686828100913051 : Int) * (21990232555520000000000) + (151784635747895476491) * (1649267441664000000000000)) * (412316860416000000000000) = (450078710341980065412469) * (1649267441664000000000000) * (21990232555520000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (1788930993686828100913051) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (151784635747895476491) (21990232555520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (450078710341980065412469) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((223616375466699526155899 : Int) * (549755813888000000000000) + (3794615893733053769699) * (206158430208000000000000)) * (1649267441664000000000000) = (1800314851414795370556289) * (206158430208000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (223616375466699526155899) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3794615893733053769699) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1800314851414795370556289) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F03.g q11EdgeS005G000082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (450078710341980065412469) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1800314851414795370556289) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((450078710341980065412469 : Int) * (1) + (0) * (412316860416000000000000)) * (412316860416000000000000) = (450078710341980065412469) * (412316860416000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (450078710341980065412469) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (450078710341980065412469) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((1800314851414795370556289 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1800314851414795370556289) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (1800314851414795370556289) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1800314851414795370556289) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F03.g q11EdgeS005G000082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F04.g q11EdgeS005G000082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (450078710341980065412469) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1800314851414795370556289) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (11566069133361623523655680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (61685702044595325459496960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-51369929940650614990370554536367745760062175517027 : Int) * (1649267441664000000000000) - (1800314851414795370556289) * (11566069133361623523655680000000000000000000000000)) * (61685702044595325459496960000000000000000000000000) = (-341308118739776343883317099714315287559736306533519) * (11566069133361623523655680000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-51369929940650614990370554536367745760062175517027) (11566069133361623523655680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1800314851414795370556289) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-341308118739776343883317099714315287559736306533519) (61685702044595325459496960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (7710712755574415682437120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (46264276533446494094622720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-34246619919116393877139335520459224362289330845317 : Int) * (412316860416000000000000) - (450078710341980065412469) * (7710712755574415682437120000000000000000000000000)) * (46264276533446494094622720000000000000000000000000) = (-255981088525099152410707070519613131789630760462527) * (7710712755574415682437120000000000000000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-34246619919116393877139335520459224362289330845317) (7710712755574415682437120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (450078710341980065412469) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-255981088525099152410707070519613131789630760462527) (46264276533446494094622720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082E0.g q11EdgeS005G000082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F03.g q11EdgeS005G000082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F04.g q11EdgeS005G000082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-341308118739776343883317099714315287559736306533519) (61685702044595325459496960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-255981088525099152410707070519613131789630760462527) (46264276533446494094622720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-11217588575) * (51539607552000000000000)) * (51539607552000000000000) = (4987838034878583314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-11217588575) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4987838034878583314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-11217588655) * (103079215104000000000000)) * (103079215104000000000000) = (9975676077341719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-11217588655) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9975676077341719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G000082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4987838034878583314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9975676077341719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (4987838034878583314171)) * (25769803776000000000000) = (4987838034878583314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4987838034878583314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4987838034878583314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (9975676077341719454039)) * (51539607552000000000000) = (9975676077341719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9975676077341719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9975676077341719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G000082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4987838034878583314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (9975676077341719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (61685702044595325459496960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (185057106133785976378490880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-341308118739776343883317099714315287559736306533519 : Int) * (51539607552000000000000) - (9975676077341719454039) * (61685702044595325459496960000000000000000000000000)) * (185057106133785976378490880000000000000000000000000) = (-1059742823496914256582769064478319951752294857100557) * (61685702044595325459496960000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-341308118739776343883317099714315287559736306533519) (61685702044595325459496960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9975676077341719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1059742823496914256582769064478319951752294857100557) (185057106133785976378490880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (46264276533446494094622720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (15421425511148831364874240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-255981088525099152410707070519613131789630760462527 : Int) * (25769803776000000000000) - (4987838034878583314171) * (46264276533446494094622720000000000000000000000000)) * (15421425511148831364874240000000000000000000000000) = (-88311901779229073970493669237648028971667284737509) * (46264276533446494094622720000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-255981088525099152410707070519613131789630760462527) (46264276533446494094622720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (4987838034878583314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-88311901779229073970493669237648028971667284737509) (15421425511148831364874240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082E0.g q11EdgeS005G000082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F03.g q11EdgeS005G000082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F04.g q11EdgeS005G000082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G000082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1059742823496914256582769064478319951752294857100557) (185057106133785976378490880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-88311901779229073970493669237648028971667284737509) (15421425511148831364874240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G000082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1059742823496914256582769064478319951752294857100557) (185057106133785976378490880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-88311901779229073970493669237648028971667284737509) (15421425511148831364874240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G000082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082E0.g q11EdgeS005G000082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F03.g q11EdgeS005G000082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F04.g q11EdgeS005G000082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G000082FS48.v))) q11EdgeS005G000082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082E0.g q11EdgeS005G000082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G000082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F00.g q11EdgeS005G000082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P00.g q11EdgeS005G000082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P01.g q11EdgeS005G000082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P02.g q11EdgeS005G000082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P03.g q11EdgeS005G000082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P04.g q11EdgeS005G000082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P05.g q11EdgeS005G000082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P06.g q11EdgeS005G000082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082P07.g q11EdgeS005G000082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F01.g q11EdgeS005G000082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F02.g q11EdgeS005G000082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F03.g q11EdgeS005G000082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G000082F04.g q11EdgeS005G000082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G000082FS48.v))) = q11EdgeS005G000082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G000082DCore_exact : q11DIcore q11EdgeS005G000082Xp q11EdgeS005G000082Yp q11EdgeS005G000082PE q11EdgeS005G000082FE q11EdgeS005G000082E0 q11EdgeS005G000082E2 q11LiteralS005G000082FS48 = q11EdgeS005G000082D := by
  refine q11DICore082_exact q11EdgeS005G000082Xp q11EdgeS005G000082Yp q11EdgeS005G000082PE q11EdgeS005G000082FE q11EdgeS005G000082E0 q11EdgeS005G000082E2 q11LiteralS005G000082FS48 q11EdgeGlobals082L11 q11EdgeS005G000082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G000082Xp = N3.frac (-109626539503050000) (91918858952217289) := by simp only [q11EdgeS005G000082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G000082Yp = N3.frac (7575581299942240819) (18383771790443457800) := by simp only [q11EdgeS005G000082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G000082FS48.c0 = N3.frac (6702882513284088756405145964111564804966341414731087499885421702238118063233913447238118020411821804923141645484872307438375719306929250861878155271050072840726354805591967275301039517501298350155413324089313686611460608649509649003954077950190071867129262795304011198589761508787472758885305819248241491378224022707870583326527492359738664505307724440871502898526580474764218514576121060147811447919505696962124076772482386757233674651947444401325751873752602620706916626882714496704680384070710713956410561129341169632120782227756864157545749560120379534973417191909164923362160367827704098749219076373237149549209715378621620190043373367014498580495572215992170834198093097887870369959433214211040183090438464404269227865767719966084312485757323458212658971237710497867839805953748314073244163217306347356970881) (17515477355829151721551544908782602462695714349987721180859609032770243847261951570351077164721050269925268520532526611862934287537154182591381942455536781434081497076807545248932511727834592172156263837852580984228796860834048992826259786344255434286274332498773096639788062030394690337352690685096136461607016789338927976296066154277179644935023070562430272918645806266202534158742985203085108354711122018176392663006792784556155622517814410457437581629408180412604797327481420945229689427417751726282382248747743301681721266183957572382611324495615542027423584698141526400268545104028996267609180715678360946613120016188098073813106200274443460243681358879521506170993898320217406069202884209978409166668220598934526572048211276669624856100221339372035464283800297958930090609803037717786196515217306347356970881) := by simp only [q11LiteralS005G000082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G000082FS48.c1 = N3.frac (-1166039787293215768829533165832794279952978196817905973768246815682095920105910984860954455904261824752001196775851334334296749628693757770364510880156192683413081659029443040693809050235715551023345904928172608333890422709784791270063038633695061527869801942728230722532070712569408201918097007576735457226212258993876865584377690443959957740111084469749369254595314961483143704528340523956196189952221048176798366864013714081610462523687457983085090055569962095254319328661280535727892090446331316737266279638311010085517561584494312865948490538674727121531985023041000581981582090549159626960744330699567160914697525821116273668694329831535846265521128057323087160966049441750974135037949326606966025175279336757256757691718525461972428849605474455891645389186265146903723479338189927592954298093406048115789117558521025557761609) (1610002692551215632662275195616505955441699671937920395230731766744740993606238771306683269220032305392607357011656821235573498907937371897498751314511364734981610547177103196604307708777508986799704368113365252471547264617147413491748402814289496142334512077593304246519269932341039186219361704029749044780873593908346945047183570548506543213744560915762257794723309148601608130600235316946622254620121569603704242439296584366860675586940160401211512240571443025255862002576985769071597450197345976495098981100044567732033069857221162913197426870695832782126104403338293305015743166469479426737612085034710206118805616252370361783167289274384008145589199921111319365771758081903082571622470384715964368663422027563699880444717482428404879230725808185075813089255283500621231170534263052940838871437473548626674777683521025557761609) := by simp only [q11LiteralS005G000082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G000082FS48.s0 = N3.frac (16182191230351782928688632123676302598852250345102543062788632738047239411786560867126612782930548805351043413697066032376748834267042009924293745388701062623444315930368743242757569762677623601227825748647850867324695101409977820166488618377288958867482134815583194145171589830091304075148089146971416314556690971159500166607666449129377133179364219087410892070675431157860809650122224302682631000519805911795727964345997135639629116696350867116019545060832175318334627138926768120336652736316309548772602192551379047054973830308342391145420999404457860636864362170441422331486608761291301777185300743490343674187953913136767217879709501299329890783266379632531157950956351261534320528361053704125255248755315324756318799200792995001804723956792672978669151746503101048876083645409277789083690611181586168000000000) (17515477355829151721551544908782602462695714349987721180859609032770243847261951570351077164721050269925268520532526611862934287537154182591381942455536781434081497076807545248932511727834592172156263837852580984228796860834048992826259786344255434286274332498773096639788062030394690337352690685096136461607016789338927976296066154277179644935023070562430272918645806266202534158742985203085108354711122018176392663006792784556155622517814410457437581629408180412604797327481420945229689427417751726282382248747743301681721266183957572382611324495615542027423584698141526400268545104028996267609180715678360946613120016188098073813106200274443460243681358879521506170993898320217406069202884209978409166668220598934526572048211276669624856100221339372035464283800297958930090609803037717786196515217306347356970881) := by simp only [q11LiteralS005G000082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G000082FS48.s1 = N3.frac (1110162098286262110702751351792939673167651176026351461504972750515728018681988469117567562582611574310392691488487712568720566604009607614942155619394726981480872923588547013973776927128290985212991866133614819825272148893696901722881657932698316601413330376321560309773799558505063288438878114781601007803611859597824475083809645422529466531782204439471735199092061528958297782950274965098379918512108600550860599851133616758159394548242888343943637561722369631458733619139097337457786735368718546102779358522224620088832129800209305961205798692569107068961062519945733637296586930651612817630648613056817837252478902381890214014263962546801831574505410731757943886676598390267987626705516773201249181100370140171845839531110673845967543047554437955553715179567555678929669025819125674255428138816909545121318304811873561500000000) (1610002692551215632662275195616505955441699671937920395230731766744740993606238771306683269220032305392607357011656821235573498907937371897498751314511364734981610547177103196604307708777508986799704368113365252471547264617147413491748402814289496142334512077593304246519269932341039186219361704029749044780873593908346945047183570548506543213744560915762257794723309148601608130600235316946622254620121569603704242439296584366860675586940160401211512240571443025255862002576985769071597450197345976495098981100044567732033069857221162913197426870695832782126104403338293305015743166469479426737612085034710206118805616252370361783167289274384008145589199921111319365771758081903082571622470384715964368663422027563699880444717482428404879230725808185075813089255283500621231170534263052940838871437473548626674777683521025557761609) := by simp only [q11LiteralS005G000082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G000082FS48.v.lo = N3.frac (-11217588655) (1099511627776) := by simp only [q11LiteralS005G000082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G000082FS48.v.hi = N3.frac (-11217588575) (1099511627776) := by simp only [q11LiteralS005G000082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G000082FS48.d.lo = N3.frac (111979553497) (274877906944) := by simp only [q11LiteralS005G000082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G000082FS48.d.hi = N3.frac (223959107433) (549755813888) := by simp only [q11LiteralS005G000082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G000082P00.g.lo = N3.frac (373682284323) (1099511627776) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G000082P00.g.hi = N3.frac (186841142205) (549755813888) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G000082P00.l.lo = N3.frac (591339753679) (1099511627776) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G000082P00.l.hi = N3.frac (295669876871) (549755813888) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G000082P00.a.lo = N3.frac (493174833337) (549755813888) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G000082P00.a.hi = N3.frac (246587416669) (274877906944) := by simp only [q11EdgeS005G000082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G000082PE.getD 0 dflt).g.lo = q11EdgeS005G000082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G000082PE.getD 0 dflt).g.lo = N3.frac (373682284323) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G000082PE.getD 0 dflt).g.hi = q11EdgeS005G000082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G000082PE.getD 0 dflt).g.hi = N3.frac (186841142205) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G000082PE.getD 0 dflt).l.lo = q11EdgeS005G000082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G000082PE.getD 0 dflt).l.lo = N3.frac (591339753679) (1099511627776) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G000082PE.getD 0 dflt).l.hi = q11EdgeS005G000082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G000082PE.getD 0 dflt).l.hi = N3.frac (295669876871) (549755813888) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G000082PE.getD 0 dflt).a.lo = q11EdgeS005G000082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G000082PE.getD 0 dflt).a.lo = N3.frac (493174833337) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G000082PE.getD 0 dflt).a.hi = q11EdgeS005G000082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G000082PE.getD 0 dflt).a.hi = N3.frac (246587416669) (274877906944) := hBridge33.trans hBridge22
  have hInt35 : 0 < (91918858952217289 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-109626539503050000 : Int) * 1 < (0 : Int) * 91918858952217289 := by decide +kernel
  have hBridge38 : q11EdgeS005G000082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-109626539503050000 : Int) * (295669876871 : Int) * (3158307944683280663526244352 : Int) = (-2025829089791288189309784375 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) = N3.frac (-2025829089791288189309784375) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-109626539503050000 : Int) * (591339753679 : Int) * (6316615889366561327052488704 : Int) = (-4051658179150921879326309375 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge48 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) = N3.frac (-4051658179150921879326309375) (6316615889366561327052488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := by decide +kernel
  have hInt50 : 0 < (18383771790443457800 : Int) := by decide +kernel
  have hInt51 : (0 : Int) * 18383771790443457800 ≤ (7575581299942240819 : Int) * 1 := by decide +kernel
  have hBridge52 : (0 : Rat) ≤ q11EdgeS005G000082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (7575581299942240819 : Int) * (493174833337 : Int) * (10106585422986498123283981926400 : Int) = (3736086045029908423636643383003 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge57 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo) = N3.frac (3736086045029908423636643383003) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (7575581299942240819 : Int) * (246587416669 : Int) * (5053292711493249061641990963200 : Int) = (1868043022518742002468292811911 : Int) * 18383771790443457800 * 274877906944 := by decide +kernel
  have hBridge62 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi) = N3.frac (1868043022518742002468292811911) (5053292711493249061641990963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-2025829089791288189309784375 : Int) * 10106585422986498123283981926400 + (3736086045029908423636643383003 : Int) * 3158307944683280663526244352) * (10106585422986498123283981926400 : Int) = (-2746567042302213782154666616997 : Int) * 3158307944683280663526244352 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) = N3.frac (-2746567042302213782154666616997) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-4051658179150921879326309375 : Int) * 5053292711493249061641990963200 + (1868043022518742002468292811911 : Int) * 6316615889366561327052488704) * (5053292711493249061641990963200 : Int) = (-1373283520801995500992754688089 : Int) * 6316615889366561327052488704 * 5053292711493249061641990963200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) = N3.frac (-1373283520801995500992754688089) (5053292711493249061641990963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G000082P01.g.lo = N3.frac (303710317937) (1099511627776) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G000082P01.g.hi = N3.frac (2372736859) (8589934592) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G000082P01.l.lo = N3.frac (33001934059) (68719476736) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G000082P01.l.hi = N3.frac (264015472477) (549755813888) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G000082P01.a.lo = N3.frac (466641387323) (549755813888) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G000082P01.a.hi = N3.frac (116660346831) (137438953472) := by simp only [q11EdgeS005G000082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G000082PE.getD 1 dflt).g.lo = q11EdgeS005G000082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G000082PE.getD 1 dflt).g.lo = N3.frac (303710317937) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G000082PE.getD 1 dflt).g.hi = q11EdgeS005G000082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G000082PE.getD 1 dflt).g.hi = N3.frac (2372736859) (8589934592) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G000082PE.getD 1 dflt).l.lo = q11EdgeS005G000082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G000082PE.getD 1 dflt).l.lo = N3.frac (33001934059) (68719476736) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G000082PE.getD 1 dflt).l.hi = q11EdgeS005G000082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G000082PE.getD 1 dflt).l.hi = N3.frac (264015472477) (549755813888) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G000082PE.getD 1 dflt).a.lo = q11EdgeS005G000082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G000082PE.getD 1 dflt).a.lo = N3.frac (466641387323) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G000082PE.getD 1 dflt).a.hi = q11EdgeS005G000082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G000082PE.getD 1 dflt).a.hi = N3.frac (116660346831) (137438953472) := hBridge89.trans hBridge78
  have hInt91 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-109626539503050000 : Int) * (264015472477 : Int) * (3158307944683280663526244352 : Int) = (-1808943913932265658284678125 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge95 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) = N3.frac (-1808943913932265658284678125) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-109626539503050000 : Int) * (33001934059 : Int) * (394788493085410082940780544 : Int) = (-226117989237250920586246875 : Int) * 91918858952217289 * 68719476736 := by decide +kernel
  have hBridge100 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) = N3.frac (-226117989237250920586246875) (394788493085410082940780544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (7575581299942240819 : Int) * (466641387323 : Int) * (10106585422986498123283981926400 : Int) = (3535079767583223035547519737537 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge105 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo) = N3.frac (3535079767583223035547519737537) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7575581299942240819 : Int) * (116660346831 : Int) * (2526646355746624530820995481600 : Int) = (883769941897699654211865494589 : Int) * 18383771790443457800 * 137438953472 := by decide +kernel
  have hBridge110 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi) = N3.frac (883769941897699654211865494589) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-1808943913932265658284678125 : Int) * 10106585422986498123283981926400 + (3535079767583223035547519737537 : Int) * 3158307944683280663526244352) * (10106585422986498123283981926400 : Int) = (-2253540757000027070963450262463 : Int) * 3158307944683280663526244352 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) = N3.frac (-2253540757000027070963450262463) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (394788493085410082940780544 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-226117989237250920586246875 : Int) * 2526646355746624530820995481600 + (883769941897699654211865494589 : Int) * 394788493085410082940780544) * (2526646355746624530820995481600 : Int) = (-563385189220706237540114505411 : Int) * 394788493085410082940780544 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) = N3.frac (-563385189220706237540114505411) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G000082P02.g.lo = N3.frac (120854362839) (549755813888) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G000082P02.g.hi = N3.frac (241708725683) (1099511627776) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G000082P02.l.lo = N3.frac (927819005933) (2199023255552) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G000082P02.l.hi = N3.frac (463909502967) (1099511627776) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G000082P02.a.lo = N3.frac (873688961525) (1099511627776) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G000082P02.a.hi = N3.frac (109211120191) (137438953472) := by simp only [q11EdgeS005G000082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G000082PE.getD 2 dflt).g.lo = q11EdgeS005G000082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G000082PE.getD 2 dflt).g.lo = N3.frac (120854362839) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G000082PE.getD 2 dflt).g.hi = q11EdgeS005G000082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G000082PE.getD 2 dflt).g.hi = N3.frac (241708725683) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G000082PE.getD 2 dflt).l.lo = q11EdgeS005G000082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G000082PE.getD 2 dflt).l.lo = N3.frac (927819005933) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G000082PE.getD 2 dflt).l.hi = q11EdgeS005G000082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G000082PE.getD 2 dflt).l.hi = N3.frac (463909502967) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G000082PE.getD 2 dflt).a.lo = q11EdgeS005G000082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G000082PE.getD 2 dflt).a.lo = N3.frac (873688961525) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G000082PE.getD 2 dflt).a.hi = q11EdgeS005G000082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G000082PE.getD 2 dflt).a.hi = N3.frac (109211120191) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-109626539503050000 : Int) * (463909502967 : Int) * (6316615889366561327052488704 : Int) = (-3178549590803257292534334375 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) = N3.frac (-3178549590803257292534334375) (6316615889366561327052488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-109626539503050000 : Int) * (927819005933 : Int) * (12633231778733122654104977408 : Int) = (-6357099181599662926349728125 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) = N3.frac (-6357099181599662926349728125) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (808526833838919849862718554112 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (7575581299942240819 : Int) * (873688961525 : Int) * (808526833838919849862718554112 : Int) = (264748070355789836945343019559 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo) = N3.frac (264748070355789836945343019559) (808526833838919849862718554112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (7575581299942240819 : Int) * (109211120191 : Int) * (2526646355746624530820995481600 : Int) = (827337719864684083441675276429 : Int) * 18383771790443457800 * 137438953472 := by decide +kernel
  have hBridge158 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi) = N3.frac (827337719864684083441675276429) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (808526833838919849862718554112 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (808526833838919849862718554112 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-3178549590803257292534334375 : Int) * 808526833838919849862718554112 + (264748070355789836945343019559 : Int) * 6316615889366561327052488704) * (808526833838919849862718554112 : Int) = (-142106277267027096499051780441 : Int) * 6316615889366561327052488704 * 808526833838919849862718554112 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) = N3.frac (-142106277267027096499051780441) (808526833838919849862718554112) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-6357099181599662926349728125 : Int) * 2526646355746624530820995481600 + (827337719864684083441675276429 : Int) * 12633231778733122654104977408) * (2526646355746624530820995481600 : Int) = (-444082116455248501828270348571 : Int) * 12633231778733122654104977408 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) = N3.frac (-444082116455248501828270348571) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G000082P03.g.lo = N3.frac (187737996617) (1099511627776) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G000082P03.g.hi = N3.frac (93868998311) (549755813888) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G000082P03.l.lo = N3.frac (399676680581) (1099511627776) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G000082P03.l.hi = N3.frac (199838340291) (549755813888) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G000082P03.a.lo = N3.frac (806707342955) (1099511627776) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G000082P03.a.hi = N3.frac (806707342957) (1099511627776) := by simp only [q11EdgeS005G000082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G000082PE.getD 3 dflt).g.lo = q11EdgeS005G000082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G000082PE.getD 3 dflt).g.lo = N3.frac (187737996617) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G000082PE.getD 3 dflt).g.hi = q11EdgeS005G000082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G000082PE.getD 3 dflt).g.hi = N3.frac (93868998311) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G000082PE.getD 3 dflt).l.lo = q11EdgeS005G000082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G000082PE.getD 3 dflt).l.lo = N3.frac (399676680581) (1099511627776) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G000082PE.getD 3 dflt).l.hi = q11EdgeS005G000082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G000082PE.getD 3 dflt).l.hi = N3.frac (199838340291) (549755813888) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G000082PE.getD 3 dflt).a.lo = q11EdgeS005G000082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G000082PE.getD 3 dflt).a.lo = N3.frac (806707342955) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G000082PE.getD 3 dflt).a.hi = q11EdgeS005G000082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G000082PE.getD 3 dflt).a.hi = N3.frac (806707342957) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-109626539503050000 : Int) * (199838340291 : Int) * (3158307944683280663526244352 : Int) = (-1369224106633453745774221875 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge191 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) = N3.frac (-1369224106633453745774221875) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-109626539503050000 : Int) * (399676680581 : Int) * (6316615889366561327052488704 : Int) = (-2738448213260055832829503125 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge196 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) = N3.frac (-2738448213260055832829503125) (6316615889366561327052488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (7575581299942240819 : Int) * (806707342955 : Int) * (4042634169194599249313592770560 : Int) = (1222255412363197997212846616029 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo) = N3.frac (1222255412363197997212846616029) (4042634169194599249313592770560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (7575581299942240819 : Int) * (806707342957 : Int) * (20213170845972996246567963852800 : Int) = (6111277061831141148664117561783 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi) = N3.frac (6111277061831141148664117561783) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-1369224106633453745774221875 : Int) * 4042634169194599249313592770560 + (1222255412363197997212846616029 : Int) * 3158307944683280663526244352) * (4042634169194599249313592770560 : Int) = (-530351444127622797378157383971 : Int) * 3158307944683280663526244352 * 4042634169194599249313592770560 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) = N3.frac (-530351444127622797378157383971) (4042634169194599249313592770560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-2738448213260055832829503125 : Int) * 20213170845972996246567963852800 + (6111277061831141148664117561783 : Int) * 6316615889366561327052488704) * (20213170845972996246567963852800 : Int) = (-2651757220601037516390292438217 : Int) * 6316615889366561327052488704 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) = N3.frac (-2651757220601037516390292438217) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G000082P04.g.lo = N3.frac (8859567205) (68719476736) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G000082P04.g.hi = N3.frac (35438268821) (274877906944) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G000082P04.l.lo = N3.frac (672663263693) (2199023255552) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G000082P04.l.hi = N3.frac (672663263695) (2199023255552) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G000082P04.a.lo = N3.frac (365736361867) (549755813888) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G000082P04.a.hi = N3.frac (91434090467) (137438953472) := by simp only [q11EdgeS005G000082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G000082PE.getD 4 dflt).g.lo = q11EdgeS005G000082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G000082PE.getD 4 dflt).g.lo = N3.frac (8859567205) (68719476736) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G000082PE.getD 4 dflt).g.hi = q11EdgeS005G000082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G000082PE.getD 4 dflt).g.hi = N3.frac (35438268821) (274877906944) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G000082PE.getD 4 dflt).l.lo = q11EdgeS005G000082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G000082PE.getD 4 dflt).l.lo = N3.frac (672663263693) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G000082PE.getD 4 dflt).l.hi = q11EdgeS005G000082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G000082PE.getD 4 dflt).l.hi = N3.frac (672663263695) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G000082PE.getD 4 dflt).a.lo = q11EdgeS005G000082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G000082PE.getD 4 dflt).a.lo = N3.frac (365736361867) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G000082PE.getD 4 dflt).a.hi = q11EdgeS005G000082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G000082PE.getD 4 dflt).a.hi = N3.frac (91434090467) (137438953472) := hBridge233.trans hBridge222
  have hInt235 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-109626539503050000 : Int) * (672663263695 : Int) * (12633231778733122654104977408 : Int) = (-4608859115606903525423109375 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) = N3.frac (-4608859115606903525423109375) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-109626539503050000 : Int) * (672663263693 : Int) * (12633231778733122654104977408 : Int) = (-4608859115593200207985228125 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) = N3.frac (-4608859115593200207985228125) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (7575581299942240819 : Int) * (365736361867 : Int) * (10106585422986498123283981926400 : Int) = (2770665543668553654376642449073 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge249 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo) = N3.frac (2770665543668553654376642449073) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (7575581299942240819 : Int) * (91434090467 : Int) * (2526646355746624530820995481600 : Int) = (692666385919032308919146172473 : Int) * 18383771790443457800 * 137438953472 := by decide +kernel
  have hBridge254 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi) = N3.frac (692666385919032308919146172473) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-4608859115606903525423109375 : Int) * 10106585422986498123283981926400 + (2770665543668553654376642449073 : Int) * 12633231778733122654104977408) * (10106585422986498123283981926400 : Int) = (-916421748816969165961845050927 : Int) * 12633231778733122654104977408 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) = N3.frac (-916421748816969165961845050927) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-4608859115593200207985228125 : Int) * 2526646355746624530820995481600 + (692666385919032308919146172473 : Int) * 12633231778733122654104977408) * (2526646355746624530820995481600 : Int) = (-229105437199607732677899452527 : Int) * 12633231778733122654104977408 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) = N3.frac (-229105437199607732677899452527) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G000082P05.g.lo = N3.frac (103561831083) (1099511627776) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G000082P05.g.hi = N3.frac (103561831087) (1099511627776) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G000082P05.l.lo = N3.frac (137619342651) (549755813888) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G000082P05.l.hi = N3.frac (275238685303) (1099511627776) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G000082P05.a.lo = N3.frac (323603050065) (549755813888) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G000082P05.a.hi = N3.frac (161801525033) (274877906944) := by simp only [q11EdgeS005G000082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G000082PE.getD 5 dflt).g.lo = q11EdgeS005G000082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G000082PE.getD 5 dflt).g.lo = N3.frac (103561831083) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G000082PE.getD 5 dflt).g.hi = q11EdgeS005G000082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G000082PE.getD 5 dflt).g.hi = N3.frac (103561831087) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G000082PE.getD 5 dflt).l.lo = q11EdgeS005G000082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G000082PE.getD 5 dflt).l.lo = N3.frac (137619342651) (549755813888) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G000082PE.getD 5 dflt).l.hi = q11EdgeS005G000082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G000082PE.getD 5 dflt).l.hi = N3.frac (275238685303) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G000082PE.getD 5 dflt).a.lo = q11EdgeS005G000082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G000082PE.getD 5 dflt).a.lo = N3.frac (323603050065) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G000082PE.getD 5 dflt).a.hi = q11EdgeS005G000082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G000082PE.getD 5 dflt).a.hi = N3.frac (161801525033) (274877906944) := hBridge281.trans hBridge270
  have hInt283 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-109626539503050000 : Int) * (275238685303 : Int) * (6316615889366561327052488704 : Int) = (-1885841537946054809917134375 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge287 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) = N3.frac (-1885841537946054809917134375) (6316615889366561327052488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-109626539503050000 : Int) * (137619342651 : Int) * (3158307944683280663526244352 : Int) = (-942920768969601575599096875 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge292 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) = N3.frac (-942920768969601575599096875) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (7575581299942240819 : Int) * (323603050065 : Int) * (2021317084597299624656796385280 : Int) = (490296242935337347471828720647 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo) = N3.frac (490296242935337347471828720647) (2021317084597299624656796385280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (7575581299942240819 : Int) * (161801525033 : Int) * (5053292711493249061641990963200 : Int) = (1225740607342131159329542922027 : Int) * 18383771790443457800 * 274877906944 := by decide +kernel
  have hBridge302 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi) = N3.frac (1225740607342131159329542922027) (5053292711493249061641990963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-1885841537946054809917134375 : Int) * 2021317084597299624656796385280 + (490296242935337347471828720647 : Int) * 6316615889366561327052488704) * (2021317084597299624656796385280 : Int) = (-113173049207400191701654279353 : Int) * 6316615889366561327052488704 * 2021317084597299624656796385280 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) = N3.frac (-113173049207400191701654279353) (2021317084597299624656796385280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-942920768969601575599096875 : Int) * 5053292711493249061641990963200 + (1225740607342131159329542922027 : Int) * 3158307944683280663526244352) * (5053292711493249061641990963200 : Int) = (-282932623009231361629012077973 : Int) * 3158307944683280663526244352 * 5053292711493249061641990963200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) = N3.frac (-282932623009231361629012077973) (5053292711493249061641990963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G000082P06.g.lo = N3.frac (72776162435) (1099511627776) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G000082P06.g.hi = N3.frac (36388081229) (549755813888) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G000082P06.l.lo = N3.frac (436346588867) (2199023255552) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G000082P06.l.hi = N3.frac (436346588937) (2199023255552) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G000082P06.a.lo = N3.frac (553357237359) (1099511627776) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G000082P06.a.hi = N3.frac (553357237361) (1099511627776) := by simp only [q11EdgeS005G000082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G000082PE.getD 6 dflt).g.lo = q11EdgeS005G000082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G000082PE.getD 6 dflt).g.lo = N3.frac (72776162435) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G000082PE.getD 6 dflt).g.hi = q11EdgeS005G000082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G000082PE.getD 6 dflt).g.hi = N3.frac (36388081229) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G000082PE.getD 6 dflt).l.lo = q11EdgeS005G000082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G000082PE.getD 6 dflt).l.lo = N3.frac (436346588867) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G000082PE.getD 6 dflt).l.hi = q11EdgeS005G000082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G000082PE.getD 6 dflt).l.hi = N3.frac (436346588937) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G000082PE.getD 6 dflt).a.lo = q11EdgeS005G000082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G000082PE.getD 6 dflt).a.lo = N3.frac (553357237359) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G000082PE.getD 6 dflt).a.hi = q11EdgeS005G000082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G000082PE.getD 6 dflt).a.hi = N3.frac (553357237361) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-109626539503050000 : Int) * (436346588937 : Int) * (12633231778733122654104977408 : Int) = (-2989697910570196912984865625 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) = N3.frac (-2989697910570196912984865625) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-109626539503050000 : Int) * (436346588867 : Int) * (12633231778733122654104977408 : Int) = (-2989697910090580802659021875 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) = N3.frac (-2989697910090580802659021875) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (7575581299942240819 : Int) * (553357237359 : Int) * (20213170845972996246567963852800 : Int) = (4192002739524540325869721557021 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo) = N3.frac (4192002739524540325869721557021) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (7575581299942240819 : Int) * (553357237361 : Int) * (20213170845972996246567963852800 : Int) = (4192002739539691488469606038659 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi) = N3.frac (4192002739539691488469606038659) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-2989697910570196912984865625 : Int) * 20213170845972996246567963852800 + (4192002739524540325869721557021 : Int) * 12633231778733122654104977408) * (20213170845972996246567963852800 : Int) = (-591513917387774734906063442979 : Int) * 12633231778733122654104977408 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) = N3.frac (-591513917387774734906063442979) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-2989697910090580802659021875 : Int) * 20213170845972996246567963852800 + (4192002739539691488469606038659 : Int) * 12633231778733122654104977408) * (20213170845972996246567963852800 : Int) = (-591513916605237795784828961341 : Int) * 12633231778733122654104977408 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) = N3.frac (-591513916605237795784828961341) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G000082P07.g.lo = N3.frac (48760452321) (1099511627776) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G000082P07.g.hi = N3.frac (24380226417) (549755813888) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G000082P07.l.lo = N3.frac (83655685899) (549755813888) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G000082P07.l.hi = N3.frac (167311372899) (1099511627776) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G000082P07.a.lo = N3.frac (56225196775) (137438953472) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G000082P07.a.hi = N3.frac (224900787101) (549755813888) := by simp only [q11EdgeS005G000082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G000082PE.getD 7 dflt).g.lo = q11EdgeS005G000082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G000082PE.getD 7 dflt).g.lo = N3.frac (48760452321) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G000082PE.getD 7 dflt).g.hi = q11EdgeS005G000082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G000082PE.getD 7 dflt).g.hi = N3.frac (24380226417) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G000082PE.getD 7 dflt).l.lo = q11EdgeS005G000082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G000082PE.getD 7 dflt).l.lo = N3.frac (83655685899) (549755813888) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G000082PE.getD 7 dflt).l.hi = q11EdgeS005G000082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G000082PE.getD 7 dflt).l.hi = N3.frac (167311372899) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G000082PE.getD 7 dflt).a.lo = q11EdgeS005G000082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G000082PE.getD 7 dflt).a.lo = N3.frac (56225196775) (137438953472) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G000082PE.getD 7 dflt).a.hi = q11EdgeS005G000082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G000082PE.getD 7 dflt).a.hi = N3.frac (224900787101) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-109626539503050000 : Int) * (167311372899 : Int) * (6316615889366561327052488704 : Int) = (-1146360426901359543615121875 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) = N3.frac (-1146360426901359543615121875) (6316615889366561327052488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-109626539503050000 : Int) * (83655685899 : Int) * (3158307944683280663526244352 : Int) = (-573180209678841647030746875 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge388 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) = N3.frac (-573180209678841647030746875) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (101065854229864981232839819264 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (7575581299942240819 : Int) * (56225196775 : Int) * (101065854229864981232839819264 : Int) = (17037541970970511447308486349 : Int) * 18383771790443457800 * 137438953472 := by decide +kernel
  have hBridge393 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo) = N3.frac (17037541970970511447308486349) (101065854229864981232839819264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (7575581299942240819 : Int) * (224900787101 : Int) * (10106585422986498123283981926400 : Int) = (1703754197104626726030790875719 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge398 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi) = N3.frac (1703754197104626726030790875719) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (101065854229864981232839819264 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (101065854229864981232839819264 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-1146360426901359543615121875 : Int) * 101065854229864981232839819264 + (17037541970970511447308486349 : Int) * 6316615889366561327052488704) * (101065854229864981232839819264 : Int) = (-1304224859451241250533463651 : Int) * 6316615889366561327052488704 * 101065854229864981232839819264 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) = N3.frac (-1304224859451241250533463651) (101065854229864981232839819264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-573180209678841647030746875 : Int) * 10106585422986498123283981926400 + (1703754197104626726030790875719 : Int) * 3158307944683280663526244352) * (10106585422986498123283981926400 : Int) = (-130422473867666544467599124281 : Int) * 3158307944683280663526244352 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) = N3.frac (-130422473867666544467599124281) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G000082P08.g.lo = N3.frac (30587292165) (1099511627776) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G000082P08.g.hi = N3.frac (30587292169) (1099511627776) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G000082P08.l.lo = N3.frac (62557886147) (549755813888) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G000082P08.l.hi = N3.frac (15639471537) (137438953472) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G000082P08.a.lo = N3.frac (42133624969) (137438953472) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G000082P08.a.hi = N3.frac (168534499877) (549755813888) := by simp only [q11EdgeS005G000082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G000082PE.getD 8 dflt).g.lo = q11EdgeS005G000082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G000082PE.getD 8 dflt).g.lo = N3.frac (30587292165) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G000082PE.getD 8 dflt).g.hi = q11EdgeS005G000082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G000082PE.getD 8 dflt).g.hi = N3.frac (30587292169) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G000082PE.getD 8 dflt).l.lo = q11EdgeS005G000082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G000082PE.getD 8 dflt).l.lo = N3.frac (62557886147) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G000082PE.getD 8 dflt).l.hi = q11EdgeS005G000082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G000082PE.getD 8 dflt).l.hi = N3.frac (15639471537) (137438953472) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G000082PE.getD 8 dflt).a.lo = q11EdgeS005G000082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G000082PE.getD 8 dflt).a.lo = N3.frac (42133624969) (137438953472) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G000082PE.getD 8 dflt).a.hi = q11EdgeS005G000082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G000082PE.getD 8 dflt).a.hi = N3.frac (168534499877) (549755813888) := hBridge425.trans hBridge414
  have hInt427 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-109626539503050000 : Int) * (15639471537 : Int) * (789576986170820165881561088 : Int) = (-107156321516109787480490625 : Int) * 91918858952217289 * 137438953472 := by decide +kernel
  have hBridge431 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) = N3.frac (-107156321516109787480490625) (789576986170820165881561088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-109626539503050000 : Int) * (62557886147 : Int) * (3158307944683280663526244352 : Int) = (-428625286057587491203021875 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge436 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) = N3.frac (-428625286057587491203021875) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (7575581299942240819 : Int) * (42133624969 : Int) * (2526646355746624530820995481600 : Int) = (319186701413935876029229409611 : Int) * 18383771790443457800 * 137438953472 := by decide +kernel
  have hBridge441 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo) = N3.frac (319186701413935876029229409611) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (7575581299942240819 : Int) * (168534499877 : Int) * (10106585422986498123283981926400 : Int) = (1276746805663319085416859879263 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi) = N3.frac (1276746805663319085416859879263) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-107156321516109787480490625 : Int) * 2526646355746624530820995481600 + (319186701413935876029229409611 : Int) * 789576986170820165881561088) * (2526646355746624530820995481600 : Int) = (-23713527437615443908340590389 : Int) * 789576986170820165881561088 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo)) = N3.frac (-23713527437615443908340590389) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-428625286057587491203021875 : Int) * 10106585422986498123283981926400 + (1276746805663319085416859879263 : Int) * 3158307944683280663526244352) * (10106585422986498123283981926400 : Int) = (-94854109720960886432810120737 : Int) * 3158307944683280663526244352 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi)) = N3.frac (-94854109720960886432810120737) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G000082F00.g.lo = N3.frac (475495465621) (549755813888) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G000082F00.g.hi = N3.frac (475495466333) (549755813888) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G000082F00.l.lo = N3.frac (1874710484337) (2199023255552) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G000082F00.l.hi = N3.frac (937355242849) (1099511627776) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G000082F00.a.lo = N3.frac (1207176325863) (1099511627776) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G000082F00.a.hi = N3.frac (1207176325865) (1099511627776) := by simp only [q11EdgeS005G000082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G000082FE.getD 0 dflt).g.lo = q11EdgeS005G000082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G000082FE.getD 0 dflt).g.lo = N3.frac (475495465621) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G000082FE.getD 0 dflt).g.hi = q11EdgeS005G000082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G000082FE.getD 0 dflt).g.hi = N3.frac (475495466333) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G000082FE.getD 0 dflt).l.lo = q11EdgeS005G000082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G000082FE.getD 0 dflt).l.lo = N3.frac (1874710484337) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G000082FE.getD 0 dflt).l.hi = q11EdgeS005G000082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G000082FE.getD 0 dflt).l.hi = N3.frac (937355242849) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G000082FE.getD 0 dflt).a.lo = q11EdgeS005G000082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G000082FE.getD 0 dflt).a.lo = N3.frac (1207176325863) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G000082FE.getD 0 dflt).a.hi = q11EdgeS005G000082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G000082FE.getD 0 dflt).a.hi = N3.frac (1207176325865) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-109626539503050000 : Int) * (937355242849 : Int) * (6316615889366561327052488704 : Int) = (-6422438222411057782886840625 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) = N3.frac (-6422438222411057782886840625) (6316615889366561327052488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-109626539503050000 : Int) * (1874710484337 : Int) * (12633231778733122654104977408 : Int) = (-12844876435497008049295490625 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) = N3.frac (-12844876435497008049295490625) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (7575581299942240819 : Int) * (1207176325863 : Int) * (20213170845972996246567963852800 : Int) = (9145062399940723645995564001797 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo) = N3.frac (9145062399940723645995564001797) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (7575581299942240819 : Int) * (1207176325865 : Int) * (4042634169194599249313592770560 : Int) = (1829012479991174961719089696687 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi) = N3.frac (1829012479991174961719089696687) (4042634169194599249313592770560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-6422438222411057782886840625 : Int) * 20213170845972996246567963852800 + (9145062399940723645995564001797 : Int) * 6316615889366561327052488704) * (20213170845972996246567963852800 : Int) = (-11406739911774661259242325998203 : Int) * 6316615889366561327052488704 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) = N3.frac (-11406739911774661259242325998203) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-12844876435497008049295490625 : Int) * 4042634169194599249313592770560 + (1829012479991174961719089696687 : Int) * 12633231778733122654104977408) * (4042634169194599249313592770560 : Int) = (-2281347979367867614055467303313 : Int) * 12633231778733122654104977408 * 4042634169194599249313592770560 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) = N3.frac (-2281347979367867614055467303313) (4042634169194599249313592770560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G000082F01.g.lo = N3.frac (1039455130399) (549755813888) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G000082F01.g.hi = N3.frac (2078910266411) (1099511627776) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G000082F01.l.lo = N3.frac (2603838204735) (2199023255552) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G000082F01.l.hi = N3.frac (162739888023) (137438953472) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G000082F01.a.lo = N3.frac (170115660261) (137438953472) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G000082F01.a.hi = N3.frac (680462641045) (549755813888) := by simp only [q11EdgeS005G000082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G000082FE.getD 1 dflt).g.lo = q11EdgeS005G000082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G000082FE.getD 1 dflt).g.lo = N3.frac (1039455130399) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G000082FE.getD 1 dflt).g.hi = q11EdgeS005G000082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G000082FE.getD 1 dflt).g.hi = N3.frac (2078910266411) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G000082FE.getD 1 dflt).l.lo = q11EdgeS005G000082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G000082FE.getD 1 dflt).l.lo = N3.frac (2603838204735) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G000082FE.getD 1 dflt).l.hi = q11EdgeS005G000082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G000082FE.getD 1 dflt).l.hi = N3.frac (162739888023) (137438953472) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G000082FE.getD 1 dflt).a.lo = q11EdgeS005G000082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G000082FE.getD 1 dflt).a.lo = N3.frac (170115660261) (137438953472) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G000082FE.getD 1 dflt).a.hi = q11EdgeS005G000082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G000082FE.getD 1 dflt).a.hi = N3.frac (680462641045) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-109626539503050000 : Int) * (162739888023 : Int) * (789576986170820165881561088 : Int) = (-1115038172692208941685634375 : Int) * 91918858952217289 * 137438953472 := by decide +kernel
  have hBridge527 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) = N3.frac (-1115038172692208941685634375) (789576986170820165881561088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-109626539503050000 : Int) * (2603838204735 : Int) * (12633231778733122654104977408 : Int) = (-17840610738183266941058859375 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) = N3.frac (-17840610738183266941058859375) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (7575581299942240819 : Int) * (170115660261 : Int) * (2526646355746624530820995481600 : Int) = (1288725014700558978088050393759 : Int) * 18383771790443457800 * 137438953472 := by decide +kernel
  have hBridge537 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo) = N3.frac (1288725014700558978088050393759) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (7575581299942240819 : Int) * (680462641045 : Int) * (2021317084597299624656796385280 : Int) = (1030980011761962298730428763171 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi) = N3.frac (1030980011761962298730428763171) (2021317084597299624656796385280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (789576986170820165881561088 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-1115038172692208941685634375 : Int) * 2526646355746624530820995481600 + (1288725014700558978088050393759 : Int) * 789576986170820165881561088) * (2526646355746624530820995481600 : Int) = (-2279397137914509635305979606241 : Int) * 789576986170820165881561088 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) = N3.frac (-2279397137914509635305979606241) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-17840610738183266941058859375 : Int) * 2021317084597299624656796385280 + (1030980011761962298730428763171 : Int) * 12633231778733122654104977408) * (2021317084597299624656796385280 : Int) = (-1823517706347360411838988736829 : Int) * 12633231778733122654104977408 * 2021317084597299624656796385280 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) = N3.frac (-1823517706347360411838988736829) (2021317084597299624656796385280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G000082F02.g.lo = N3.frac (1763817224491) (549755813888) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G000082F02.g.hi = N3.frac (1763817224495) (549755813888) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G000082F02.l.lo = N3.frac (3169056088603) (2199023255552) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G000082F02.l.hi = N3.frac (3169056088605) (2199023255552) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G000082F02.a.lo = N3.frac (1446079139811) (1099511627776) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G000082F02.a.hi = N3.frac (1446079139813) (1099511627776) := by simp only [q11EdgeS005G000082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G000082FE.getD 2 dflt).g.lo = q11EdgeS005G000082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G000082FE.getD 2 dflt).g.lo = N3.frac (1763817224491) (549755813888) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G000082FE.getD 2 dflt).g.hi = q11EdgeS005G000082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G000082FE.getD 2 dflt).g.hi = N3.frac (1763817224495) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G000082FE.getD 2 dflt).l.lo = q11EdgeS005G000082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G000082FE.getD 2 dflt).l.lo = N3.frac (3169056088603) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G000082FE.getD 2 dflt).l.hi = q11EdgeS005G000082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G000082FE.getD 2 dflt).l.hi = N3.frac (3169056088605) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G000082FE.getD 2 dflt).a.lo = q11EdgeS005G000082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G000082FE.getD 2 dflt).a.lo = N3.frac (1446079139811) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G000082FE.getD 2 dflt).a.hi = q11EdgeS005G000082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G000082FE.getD 2 dflt).a.hi = N3.frac (1446079139813) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-109626539503050000 : Int) * (3169056088605 : Int) * (12633231778733122654104977408 : Int) = (-21713290780302322091734078125 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) = N3.frac (-21713290780302322091734078125) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-109626539503050000 : Int) * (3169056088603 : Int) * (12633231778733122654104977408 : Int) = (-21713290780288618774296196875 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) = N3.frac (-21713290780288618774296196875) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (7575581299942240819 : Int) * (1446079139811 : Int) * (20213170845972996246567963852800 : Int) = (10954890089788772787523332145209 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo) = N3.frac (10954890089788772787523332145209) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (7575581299942240819 : Int) * (1446079139813 : Int) * (20213170845972996246567963852800 : Int) = (10954890089803923950123216626847 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi) = N3.frac (10954890089803923950123216626847) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-21713290780302322091734078125 : Int) * 20213170845972996246567963852800 + (10954890089788772787523332145209 : Int) * 12633231778733122654104977408) * (20213170845972996246567963852800 : Int) = (-23786375158694942559251192854791 : Int) * 12633231778733122654104977408 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) = N3.frac (-23786375158694942559251192854791) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-21713290780288618774296196875 : Int) * 20213170845972996246567963852800 + (10954890089803923950123216626847 : Int) * 12633231778733122654104977408) * (20213170845972996246567963852800 : Int) = (-23786375158657866088750698373153 : Int) * 12633231778733122654104977408 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) = N3.frac (-23786375158657866088750698373153) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G000082F03.g.lo = N3.frac (5229882941965) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G000082F03.g.hi = N3.frac (5229882941973) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G000082F03.l.lo = N3.frac (1812526648313) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G000082F03.l.hi = N3.frac (906263324157) (549755813888) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G000082F03.a.lo = N3.frac (1499567252531) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G000082F03.a.hi = N3.frac (1499567252533) (1099511627776) := by simp only [q11EdgeS005G000082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G000082FE.getD 3 dflt).g.lo = q11EdgeS005G000082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G000082FE.getD 3 dflt).g.lo = N3.frac (5229882941965) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G000082FE.getD 3 dflt).g.hi = q11EdgeS005G000082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G000082FE.getD 3 dflt).g.hi = N3.frac (5229882941973) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G000082FE.getD 3 dflt).l.lo = q11EdgeS005G000082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G000082FE.getD 3 dflt).l.lo = N3.frac (1812526648313) (1099511627776) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G000082FE.getD 3 dflt).l.hi = q11EdgeS005G000082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G000082FE.getD 3 dflt).l.hi = N3.frac (906263324157) (549755813888) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G000082FE.getD 3 dflt).a.lo = q11EdgeS005G000082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G000082FE.getD 3 dflt).a.lo = N3.frac (1499567252531) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G000082FE.getD 3 dflt).a.hi = q11EdgeS005G000082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G000082FE.getD 3 dflt).a.hi = N3.frac (1499567252533) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-109626539503050000 : Int) * (906263324157 : Int) * (3158307944683280663526244352 : Int) = (-6209407006616422990011178125 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge623 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) = N3.frac (-6209407006616422990011178125) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-109626539503050000 : Int) * (1812526648313 : Int) * (6316615889366561327052488704 : Int) = (-12418814013225994321303415625 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge628 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) = N3.frac (-12418814013225994321303415625) (6316615889366561327052488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (7575581299942240819 : Int) * (1499567252531 : Int) * (20213170845972996246567963852800 : Int) = (11360093636279607493939389262889 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo) = N3.frac (11360093636279607493939389262889) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (7575581299942240819 : Int) * (1499567252533 : Int) * (20213170845972996246567963852800 : Int) = (11360093636294758656539273744527 : Int) * 18383771790443457800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi) = N3.frac (11360093636294758656539273744527) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-6209407006616422990011178125 : Int) * 20213170845972996246567963852800 + (11360093636279607493939389262889 : Int) * 3158307944683280663526244352) * (20213170845972996246567963852800 : Int) = (-28380111206065499642132150737111 : Int) * 3158307944683280663526244352 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)) = N3.frac (-28380111206065499642132150737111) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-12418814013225994321303415625 : Int) * 20213170845972996246567963852800 + (11360093636294758656539273744527 : Int) * 6316615889366561327052488704) * (20213170845972996246567963852800 : Int) = (-28380111206028423171631656255473 : Int) * 6316615889366561327052488704 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)) = N3.frac (-28380111206028423171631656255473) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G000082F04.g.lo = N3.frac (7140171101419) (1099511627776) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G000082F04.g.hi = N3.frac (1785042775357) (274877906944) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G000082F04.l.lo = N3.frac (4005536641747) (2199023255552) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G000082F04.l.hi = N3.frac (4005536641749) (2199023255552) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G000082F04.a.lo = N3.frac (96007741165) (68719476736) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G000082F04.a.hi = N3.frac (768061929321) (549755813888) := by simp only [q11EdgeS005G000082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G000082FE.getD 4 dflt).g.lo = q11EdgeS005G000082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G000082FE.getD 4 dflt).g.lo = N3.frac (7140171101419) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G000082FE.getD 4 dflt).g.hi = q11EdgeS005G000082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G000082FE.getD 4 dflt).g.hi = N3.frac (1785042775357) (274877906944) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G000082FE.getD 4 dflt).l.lo = q11EdgeS005G000082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G000082FE.getD 4 dflt).l.lo = N3.frac (4005536641747) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G000082FE.getD 4 dflt).l.hi = q11EdgeS005G000082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G000082FE.getD 4 dflt).l.hi = N3.frac (4005536641749) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G000082FE.getD 4 dflt).a.lo = q11EdgeS005G000082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G000082FE.getD 4 dflt).a.lo = N3.frac (96007741165) (68719476736) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G000082FE.getD 4 dflt).a.hi = q11EdgeS005G000082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G000082FE.getD 4 dflt).a.hi = N3.frac (768061929321) (549755813888) := hBridge665.trans hBridge654
  have hInt667 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-109626539503050000 : Int) * (4005536641749 : Int) * (12633231778733122654104977408 : Int) = (-27444570055475686521427153125 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.hi) = N3.frac (-27444570055475686521427153125) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-109626539503050000 : Int) * (4005536641747 : Int) * (12633231778733122654104977408 : Int) = (-27444570055461983203989271875 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.lo) = N3.frac (-27444570055461983203989271875) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (252664635574662453082099548160 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (7575581299942240819 : Int) * (96007741165 : Int) * (252664635574662453082099548160 : Int) = (145462889723853777200129922827 : Int) * 18383771790443457800 * 68719476736 := by decide +kernel
  have hBridge681 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.lo) = N3.frac (145462889723853777200129922827) (252664635574662453082099548160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (7575581299942240819 : Int) * (768061929321 : Int) * (10106585422986498123283981926400 : Int) = (5818515588961726669305139153899 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.hi) = N3.frac (5818515588961726669305139153899) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (252664635574662453082099548160 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (252664635574662453082099548160 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-27444570055475686521427153125 : Int) * 252664635574662453082099548160 + (145462889723853777200129922827 : Int) * 12633231778733122654104977408) * (252664635574662453082099548160 : Int) = (-403428511385659953228413139673 : Int) * 12633231778733122654104977408 * 252664635574662453082099548160 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.lo)) = N3.frac (-403428511385659953228413139673) (252664635574662453082099548160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-27444570055461983203989271875 : Int) * 10106585422986498123283981926400 + (5818515588961726669305139153899 : Int) * 12633231778733122654104977408) * (10106585422986498123283981926400 : Int) = (-16137140455407859893886278346101 : Int) * 12633231778733122654104977408 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.hi)) = N3.frac (-16137140455407859893886278346101) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G000082E0.g.lo = N3.frac (536957284333) (1099511627776) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G000082E0.g.hi = N3.frac (268478642169) (549755813888) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G000082E0.l.lo = N3.frac (713805546103) (1099511627776) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G000082E0.l.hi = N3.frac (1427611092209) (2199023255552) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G000082E0.a.lo = N3.frac (538024377937) (549755813888) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G000082E0.a.hi = N3.frac (269012188969) (274877906944) := by simp only [q11EdgeS005G000082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-109626539503050000 : Int) * (1427611092209 : Int) * (12633231778733122654104977408 : Int) = (-9781503987190143411671090625 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) = N3.frac (-9781503987190143411671090625) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-109626539503050000 : Int) * (713805546103 : Int) * (6316615889366561327052488704 : Int) = (-4890751993584794217757134375 : Int) * 91918858952217289 * 1099511627776 := by decide +kernel
  have hBridge712 : (q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) = N3.frac (-4890751993584794217757134375) (6316615889366561327052488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (7575581299942240819 : Int) * (538024377937 : Int) * (10106585422986498123283981926400 : Int) = (4075847416412593930672324410403 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge717 : (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo) = N3.frac (4075847416412593930672324410403) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (7575581299942240819 : Int) * (269012188969 : Int) * (5053292711493249061641990963200 : Int) = (2037923708210084755986133325611 : Int) * 18383771790443457800 * 274877906944 := by decide +kernel
  have hBridge722 : (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi) = N3.frac (2037923708210084755986133325611) (5053292711493249061641990963200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-9781503987190143411671090625 : Int) * 10106585422986498123283981926400 + (4075847416412593930672324410403 : Int) * 12633231778733122654104977408) * (10106585422986498123283981926400 : Int) = (-3749355773339520798664548089597 : Int) * 12633231778733122654104977408 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)) = N3.frac (-3749355773339520798664548089597) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (6316615889366561327052488704 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-4890751993584794217757134375 : Int) * 5053292711493249061641990963200 + (2037923708210084755986133325611 : Int) * 6316615889366561327052488704) * (5053292711493249061641990963200 : Int) = (-1874677886657750618219574174389 : Int) * 6316615889366561327052488704 * 5053292711493249061641990963200 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)) = N3.frac (-1874677886657750618219574174389) (5053292711493249061641990963200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G000082E2.g.lo = N3.frac (-40657650829) (1099511627776) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G000082E2.g.hi = N3.frac (-20328825411) (549755813888) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G000082E2.l.lo = N3.frac (297596488509) (2199023255552) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G000082E2.l.hi = N3.frac (74399122133) (549755813888) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G000082E2.a.lo = N3.frac (-25286361883) (68719476736) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G000082E2.a.hi = N3.frac (-202290895063) (549755813888) := by simp only [q11EdgeS005G000082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-109626539503050000 : Int) * (74399122133 : Int) * (3158307944683280663526244352 : Int) = (-509757393844097879750353125 : Int) * 91918858952217289 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) = N3.frac (-509757393844097879750353125) (3158307944683280663526244352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-109626539503050000 : Int) * (297596488509 : Int) * (12633231778733122654104977408 : Int) = (-2039029575218803368465778125 : Int) * 91918858952217289 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) = N3.frac (-2039029575218803368465778125) (12633231778733122654104977408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (1263323177873312265410497740800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (7575581299942240819 : Int) * (-25286361883 : Int) * (1263323177873312265410497740800 : Int) = (-191558890224427068347168302177 : Int) * 18383771790443457800 * 68719476736 := by decide +kernel
  have hBridge753 : (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo) = N3.frac (-191558890224427068347168302177) (1263323177873312265410497740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (18383771790443457800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (7575581299942240819 : Int) * (-202290895063 : Int) * (10106585422986498123283981926400 : Int) = (-1532471121787840965477404176597 : Int) * 18383771790443457800 * 549755813888 := by decide +kernel
  have hBridge758 : (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi) = N3.frac (-1532471121787840965477404176597) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (3158307944683280663526244352 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (1263323177873312265410497740800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (1263323177873312265410497740800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-509757393844097879750353125 : Int) * 1263323177873312265410497740800 + (-191558890224427068347168302177 : Int) * 3158307944683280663526244352) * (1263323177873312265410497740800 : Int) = (-395461847762066220247309552177 : Int) * 3158307944683280663526244352 * 1263323177873312265410497740800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo)) = N3.frac (-395461847762066220247309552177) (1263323177873312265410497740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (12633231778733122654104977408 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-2039029575218803368465778125 : Int) * 10106585422986498123283981926400 + (-1532471121787840965477404176597 : Int) * 12633231778733122654104977408) * (10106585422986498123283981926400 : Int) = (-3163694781962883660250026676597 : Int) * 12633231778733122654104977408 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi)) = N3.frac (-3163694781962883660250026676597) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
  have hBridge769 : (3000000000000 : Rat) = N3.frac (3000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3000000000000 : Int)
  have hBridge770 : (denominator : Rat) = (3000000000000 : Rat) := by simp only [denominator, Nat.cast_ofNat]
  have hBridge771 : (denominator : Rat) = N3.frac (3000000000000) (1) := hBridge770.trans hBridge769
  have hInt772 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt773 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt774 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt775 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt776 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge777 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge4).trans (N3.div hInt772 hInt775 hInt773 hInt774 hInt776)
  have hBridge778 : (28 : Rat) = N3.frac (28) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (28 : Int)
  have hBridge779 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = (28 : Rat) := by rfl
  have hBridge780 : ((pinnedMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (28) (1) := hBridge779.trans hBridge778
  have hInt781 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt782 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt783 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt784 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt785 : (28 : Int) * 1 * (750000000000 : Int) = (7 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge786 : (((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (7) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge780 hBridge771).trans (N3.div hInt781 hInt784 hInt782 hInt783 hInt785)
  have hInt787 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt788 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt789 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt790 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt791 : (7 : Int) * 8 * (93750000000 : Int) = (7 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge792 : ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (7) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge786 hBridge777).trans (N3.div hInt787 hInt790 hInt788 hInt789 hInt791)
  have hBridge793 : (q11RhoPQ 0) = ((((pinnedMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge794 : (q11RhoPQ 0) = N3.frac (7) (93750000000) := hBridge793.trans hBridge792
  have hInt795 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-2746567042302213782154666616997 : Int) * 2526646355746624530820995481600 - (-563385189220706237540114505411 : Int) * 10106585422986498123283981926400) * (10106585422986498123283981926400 : Int) = (-493026285419388831994208595353 : Int) * 10106585422986498123283981926400 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))) = N3.frac (-493026285419388831994208595353) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-1373283520801995500992754688089 : Int) * 10106585422986498123283981926400 - (-2253540757000027070963450262463 : Int) * 5053292711493249061641990963200) * (2021317084597299624656796385280 : Int) = (-98605256920792786204411822743 : Int) * 5053292711493249061641990963200 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))) = N3.frac (-98605256920792786204411822743) (2021317084597299624656796385280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-493026285419388831994208595353 : Int) * (947492383404984199057873305600000000000000 : Int) = (-3451183997935721823959460167471 : Int) * 93750000000 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)))) = N3.frac (-3451183997935721823959460167471) (947492383404984199057873305600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (63166158893665613270524887040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-98605256920792786204411822743 : Int) * (63166158893665613270524887040000000000000 : Int) = (-230078932815183167810294253067 : Int) * 93750000000 * 2021317084597299624656796385280 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)))) = N3.frac (-230078932815183167810294253067) (63166158893665613270524887040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 947492383404984199057873305600000000000000 + (-3451183997935721823959460167471 : Int) * 1) * (947492383404984199057873305600000000000000 : Int) = (-3451183997935721823959460167471 : Int) * 1 * 947492383404984199057873305600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) = N3.frac (-3451183997935721823959460167471) (947492383404984199057873305600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (63166158893665613270524887040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (63166158893665613270524887040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 63166158893665613270524887040000000000000 + (-230078932815183167810294253067 : Int) * 1) * (63166158893665613270524887040000000000000 : Int) = (-230078932815183167810294253067 : Int) * 1 * 63166158893665613270524887040000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) = N3.frac (-230078932815183167810294253067) (63166158893665613270524887040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
  have hBridge829 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge830 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge831 : ((pinnedMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge830.trans hBridge829
  have hInt832 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt833 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt834 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt835 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt836 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge837 : (((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge831 hBridge771).trans (N3.div hInt832 hInt835 hInt833 hInt834 hInt836)
  have hInt838 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt839 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt840 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt841 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt842 : (0 : Int) * 8 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge843 : ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge837 hBridge777).trans (N3.div hInt838 hInt841 hInt839 hInt840 hInt842)
  have hBridge844 : (q11RhoPQ 1) = ((((pinnedMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge845 : (q11RhoPQ 1) = N3.frac (0) (1) := hBridge844.trans hBridge843
  have hInt846 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-2253540757000027070963450262463 : Int) * 2526646355746624530820995481600 - (-444082116455248501828270348571 : Int) * 10106585422986498123283981926400) * (10106585422986498123283981926400 : Int) = (-477212291179033063650368868179 : Int) * 10106585422986498123283981926400 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))) = N3.frac (-477212291179033063650368868179) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (808526833838919849862718554112 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-563385189220706237540114505411 : Int) * 808526833838919849862718554112 - (-142106277267027096499051780441 : Int) * 2526646355746624530820995481600) * (20213170845972996246567963852800 : Int) = (-954424582089972487844621532263 : Int) * 2526646355746624530820995481600 * 808526833838919849862718554112 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))) = N3.frac (-954424582089972487844621532263) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-477212291179033063650368868179 : Int) * (1 : Int) = (0 : Int) * 1 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-954424582089972487844621532263 : Int) * (1 : Int) = (0 : Int) * 1 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-3451183997935721823959460167471 : Int) * 1 + (0 : Int) * 947492383404984199057873305600000000000000) * (947492383404984199057873305600000000000000 : Int) = (-3451183997935721823959460167471 : Int) * 947492383404984199057873305600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) = N3.frac (-3451183997935721823959460167471) (947492383404984199057873305600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (63166158893665613270524887040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (63166158893665613270524887040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-230078932815183167810294253067 : Int) * 1 + (0 : Int) * 63166158893665613270524887040000000000000) * (63166158893665613270524887040000000000000 : Int) = (-230078932815183167810294253067 : Int) * 63166158893665613270524887040000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) = N3.frac (-230078932815183167810294253067) (63166158893665613270524887040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
  have hBridge880 : (107702656325 : Rat) = N3.frac (107702656325) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (107702656325 : Int)
  have hBridge881 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = (107702656325 : Rat) := by rfl
  have hBridge882 : ((pinnedMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (107702656325) (1) := hBridge881.trans hBridge880
  have hInt883 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt884 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt885 : (120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt886 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt887 : (107702656325 : Int) * 1 * (120000000000 : Int) = (4308106253 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge888 : (((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (4308106253) (120000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge882 hBridge771).trans (N3.div hInt883 hInt886 hInt884 hInt885 hInt887)
  have hInt889 : (120000000000 : Int) ≠ 0 := by decide +kernel
  have hInt890 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt891 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt892 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt893 : (4308106253 : Int) * 8 * (15000000000 : Int) = (4308106253 : Int) * 120000000000 * (1 : Int) := by decide +kernel
  have hBridge894 : ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (4308106253) (15000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge888 hBridge777).trans (N3.div hInt889 hInt892 hInt890 hInt891 hInt893)
  have hBridge895 : (q11RhoPQ 2) = ((((pinnedMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge896 : (q11RhoPQ 2) = N3.frac (4308106253) (15000000000) := hBridge895.trans hBridge894
  have hInt897 : (808526833838919849862718554112 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-142106277267027096499051780441 : Int) * 20213170845972996246567963852800 - (-2651757220601037516390292438217 : Int) * 808526833838919849862718554112) * (2526646355746624530820995481600 : Int) = (-112612463884329987010750259101 : Int) * 808526833838919849862718554112 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))) = N3.frac (-112612463884329987010750259101) (2526646355746624530820995481600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-444082116455248501828270348571 : Int) * 4042634169194599249313592770560 - (-530351444127622797378157383971 : Int) * 2526646355746624530820995481600) * (20213170845972996246567963852800 : Int) = (-900899711003874027735375868713 : Int) * 2526646355746624530820995481600 * 4042634169194599249313592770560 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))) = N3.frac (-900899711003874027735375868713) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (37899695336199367962314932224000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-112612463884329987010750259101 : Int) * (37899695336199367962314932224000000000000 : Int) = (-485146459825818685756421969454388258553 : Int) * 15000000000 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)))) = N3.frac (-485146459825818685756421969454388258553) (37899695336199367962314932224000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (101065854229864981232839819264000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-900899711003874027735375868713 : Int) * (101065854229864981232839819264000000000000 : Int) = (-1293723892767227535370356069769260787463 : Int) * 15000000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)))) = N3.frac (-1293723892767227535370356069769260787463) (101065854229864981232839819264000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (37899695336199367962314932224000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (7402284245351439055139635200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-3451183997935721823959460167471 : Int) * 37899695336199367962314932224000000000000 + (-485146459825818685756421969454388258553 : Int) * 947492383404984199057873305600000000000000) * (7402284245351439055139635200000000000000 : Int) = (-94755167961692587045673992658743489307 : Int) * 947492383404984199057873305600000000000000 * 37899695336199367962314932224000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) = N3.frac (-94755167961692587045673992658743489307) (7402284245351439055139635200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (63166158893665613270524887040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (101065854229864981232839819264000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (505329271149324906164199096320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-230078932815183167810294253067 : Int) * 101065854229864981232839819264000000000000 + (-1293723892767227535370356069769260787463 : Int) * 63166158893665613270524887040000000000000) * (505329271149324906164199096320000000000000 : Int) = (-6468619465676769139373245691328657961851 : Int) * 63166158893665613270524887040000000000000 * 101065854229864981232839819264000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) = N3.frac (-6468619465676769139373245691328657961851) (505329271149324906164199096320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
  have hBridge931 : (206939134529 : Rat) = N3.frac (206939134529) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (206939134529 : Int)
  have hBridge932 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = (206939134529 : Rat) := by rfl
  have hBridge933 : ((pinnedMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (206939134529) (1) := hBridge932.trans hBridge931
  have hInt934 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt935 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt936 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt937 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt938 : (206939134529 : Int) * 1 * (3000000000000 : Int) = (206939134529 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge939 : (((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (206939134529) (3000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge933 hBridge771).trans (N3.div hInt934 hInt937 hInt935 hInt936 hInt938)
  have hInt940 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt941 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt942 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt943 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt944 : (206939134529 : Int) * 8 * (375000000000 : Int) = (206939134529 : Int) * 3000000000000 * (1 : Int) := by decide +kernel
  have hBridge945 : ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (206939134529) (375000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge939 hBridge777).trans (N3.div hInt940 hInt943 hInt941 hInt942 hInt944)
  have hBridge946 : (q11RhoPQ 3) = ((((pinnedMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge947 : (q11RhoPQ 3) = N3.frac (206939134529) (375000000000) := hBridge946.trans hBridge945
  have hInt948 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-530351444127622797378157383971 : Int) * 2526646355746624530820995481600 - (-229105437199607732677899452527 : Int) * 4042634169194599249313592770560) * (20213170845972996246567963852800 : Int) = (-818913723041252125467591299639 : Int) * 4042634169194599249313592770560 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))) = N3.frac (-818913723041252125467591299639) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-2651757220601037516390292438217 : Int) * 10106585422986498123283981926400 - (-916421748816969165961845050927 : Int) * 20213170845972996246567963852800) * (20213170845972996246567963852800 : Int) = (-818913722967099184466602336363 : Int) * 20213170845972996246567963852800 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))) = N3.frac (-818913722967099184466602336363) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (7579939067239873592462986444800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-818913723041252125467591299639 : Int) * (7579939067239873592462986444800000000000000 : Int) = (-169465297100077920608745062985584970135031 : Int) * 375000000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)))) = N3.frac (-169465297100077920608745062985584970135031) (7579939067239873592462986444800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (7579939067239873592462986444800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-818913722967099184466602336363 : Int) * (7579939067239873592462986444800000000000000 : Int) = (-169465297084732775175220407992168565578027 : Int) * 375000000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)))) = N3.frac (-169465297084732775175220407992168565578027) (7579939067239873592462986444800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (7402284245351439055139635200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (7579939067239873592462986444800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (2526646355746624530820995481600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-94755167961692587045673992658743489307 : Int) * 7579939067239873592462986444800000000000000 + (-169465297100077920608745062985584970135031 : Int) * 7402284245351439055139635200000000000000) * (2526646355746624530820995481600000000000000 : Int) = (-88831529697617043247838410489379434395133 : Int) * 7402284245351439055139635200000000000000 * 7579939067239873592462986444800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) = N3.frac (-88831529697617043247838410489379434395133) (2526646355746624530820995481600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (505329271149324906164199096320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (7579939067239873592462986444800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (236873095851246049764468326400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-6468619465676769139373245691328657961851 : Int) * 7579939067239873592462986444800000000000000 + (-169465297084732775175220407992168565578027 : Int) * 505329271149324906164199096320000000000000) * (236873095851246049764468326400000000000000 : Int) = (-8327955908433884758306846667565576093931 : Int) * 505329271149324906164199096320000000000000 * 7579939067239873592462986444800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) = N3.frac (-8327955908433884758306846667565576093931) (236873095851246049764468326400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
  have hBridge982 : (260854191850 : Rat) = N3.frac (260854191850) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (260854191850 : Int)
  have hBridge983 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = (260854191850 : Rat) := by rfl
  have hBridge984 : ((pinnedMassUnits.getD 4 0 : Nat) : Rat) = N3.frac (260854191850) (1) := hBridge983.trans hBridge982
  have hInt985 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt986 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt987 : (60000000000 : Int) ≠ 0 := by decide +kernel
  have hInt988 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt989 : (260854191850 : Int) * 1 * (60000000000 : Int) = (5217083837 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge990 : (((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (5217083837) (60000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge984 hBridge771).trans (N3.div hInt985 hInt988 hInt986 hInt987 hInt989)
  have hInt991 : (60000000000 : Int) ≠ 0 := by decide +kernel
  have hInt992 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt993 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt994 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt995 : (5217083837 : Int) * 8 * (7500000000 : Int) = (5217083837 : Int) * 60000000000 * (1 : Int) := by decide +kernel
  have hBridge996 : ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (5217083837) (7500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge990 hBridge777).trans (N3.div hInt991 hInt994 hInt992 hInt993 hInt995)
  have hBridge997 : (q11RhoPQ 4) = ((((pinnedMassUnits.getD 4 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge998 : (q11RhoPQ 4) = N3.frac (5217083837) (7500000000) := hBridge997.trans hBridge996
  have hInt999 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-916421748816969165961845050927 : Int) * 5053292711493249061641990963200 - (-282932623009231361629012077973 : Int) * 10106585422986498123283981926400) * (10106585422986498123283981926400 : Int) = (-350556502798506442703820894981 : Int) * 10106585422986498123283981926400 * 5053292711493249061641990963200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))) = N3.frac (-350556502798506442703820894981) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-229105437199607732677899452527 : Int) * 2021317084597299624656796385280 - (-113173049207400191701654279353 : Int) * 2526646355746624530820995481600) * (10106585422986498123283981926400 : Int) = (-350556502761429972203326413343 : Int) * 2526646355746624530820995481600 * 2021317084597299624656796385280 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))) = N3.frac (-350556502761429972203326413343) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (25266463557466245308209954816000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-350556502798506442703820894981 : Int) * (25266463557466245308209954816000000000000 : Int) = (-609627554901777743323490189782749840699 : Int) * 7500000000 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)))) = N3.frac (-609627554901777743323490189782749840699) (25266463557466245308209954816000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (75799390672398735924629864448000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-350556502761429972203326413343 : Int) * (75799390672398735924629864448000000000000 : Int) = (-1828882664511902174989333508686946437091 : Int) * 7500000000 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)))) = N3.frac (-1828882664511902174989333508686946437091) (75799390672398735924629864448000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (2526646355746624530820995481600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (25266463557466245308209954816000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (2526646355746624530820995481600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-88831529697617043247838410489379434395133 : Int) * 25266463557466245308209954816000000000000 + (-609627554901777743323490189782749840699 : Int) * 2526646355746624530820995481600000000000000) * (2526646355746624530820995481600000000000000 : Int) = (-149794285187794817580187429467654418465033 : Int) * 2526646355746624530820995481600000000000000 * 25266463557466245308209954816000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) = N3.frac (-149794285187794817580187429467654418465033) (2526646355746624530820995481600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (236873095851246049764468326400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (75799390672398735924629864448000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (1894984766809968398115746611200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-8327955908433884758306846667565576093931 : Int) * 75799390672398735924629864448000000000000 + (-1828882664511902174989333508686946437091 : Int) * 236873095851246049764468326400000000000000) * (1894984766809968398115746611200000000000000 : Int) = (-112345713880268632441188111057698269678723 : Int) * 236873095851246049764468326400000000000000 * 75799390672398735924629864448000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) = N3.frac (-112345713880268632441188111057698269678723) (1894984766809968398115746611200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
  have hBridge1033 : (321658806124 : Rat) = N3.frac (321658806124) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (321658806124 : Int)
  have hBridge1034 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = (321658806124 : Rat) := by rfl
  have hBridge1035 : ((pinnedMassUnits.getD 5 0 : Nat) : Rat) = N3.frac (321658806124) (1) := hBridge1034.trans hBridge1033
  have hInt1036 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1037 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1038 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1039 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1040 : (321658806124 : Int) * 1 * (750000000000 : Int) = (80414701531 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1041 : (((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (80414701531) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1035 hBridge771).trans (N3.div hInt1036 hInt1039 hInt1037 hInt1038 hInt1040)
  have hInt1042 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1043 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1044 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1045 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1046 : (80414701531 : Int) * 8 * (93750000000 : Int) = (80414701531 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1047 : ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (80414701531) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1041 hBridge777).trans (N3.div hInt1042 hInt1045 hInt1043 hInt1044 hInt1046)
  have hBridge1048 : (q11RhoPQ 5) = ((((pinnedMassUnits.getD 5 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1049 : (q11RhoPQ 5) = N3.frac (80414701531) (93750000000) := hBridge1048.trans hBridge1047
  have hInt1050 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-113173049207400191701654279353 : Int) * 20213170845972996246567963852800 - (-591513916605237795784828961341 : Int) * 2021317084597299624656796385280) * (20213170845972996246567963852800 : Int) = (-540216575468764121231713832189 : Int) * 2021317084597299624656796385280 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))) = N3.frac (-540216575468764121231713832189) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-282932623009231361629012077973 : Int) * 20213170845972996246567963852800 - (-591513917387774734906063442979 : Int) * 5053292711493249061641990963200) * (20213170845972996246567963852800 : Int) = (-540216574649150711609984868913 : Int) * 5053292711493249061641990963200 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))) = N3.frac (-540216574649150711609984868913) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (1894984766809968398115746611200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-540216575468764121231713832189 : Int) * (1894984766809968398115746611200000000000000 : Int) = (-43441354678419603222289767907082655381359 : Int) * 93750000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)))) = N3.frac (-43441354678419603222289767907082655381359) (1894984766809968398115746611200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (1894984766809968398115746611200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-540216574649150711609984868913 : Int) * (1894984766809968398115746611200000000000000 : Int) = (-43441354612510635516753189713065055405803 : Int) * 93750000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)))) = N3.frac (-43441354612510635516753189713065055405803) (1894984766809968398115746611200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (2526646355746624530820995481600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (1894984766809968398115746611200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (1515987813447974718492597288960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-149794285187794817580187429467654418465033 : Int) * 1894984766809968398115746611200000000000000 + (-43441354678419603222289767907082655381359 : Int) * 2526646355746624530820995481600000000000000) * (1515987813447974718492597288960000000000000 : Int) = (-124629654855412573125944272006258775384107 : Int) * 2526646355746624530820995481600000000000000 * 1894984766809968398115746611200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))))) = N3.frac (-124629654855412573125944272006258775384107) (1515987813447974718492597288960000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (1894984766809968398115746611200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (1894984766809968398115746611200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-112345713880268632441188111057698269678723 : Int) * 1894984766809968398115746611200000000000000 + (-43441354612510635516753189713065055405803 : Int) * 1894984766809968398115746611200000000000000) * (947492383404984199057873305600000000000000 : Int) = (-77893534246389633978970650385381662542263 : Int) * 1894984766809968398115746611200000000000000 * 1894984766809968398115746611200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))))) = N3.frac (-77893534246389633978970650385381662542263) (947492383404984199057873305600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
  have hBridge1084 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1085 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1086 : ((pinnedMassUnits.getD 6 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1085.trans hBridge1084
  have hInt1087 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1088 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1089 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1090 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1091 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1092 : (((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1086 hBridge771).trans (N3.div hInt1087 hInt1090 hInt1088 hInt1089 hInt1091)
  have hInt1093 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1094 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1095 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1096 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1097 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1098 : ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1092 hBridge777).trans (N3.div hInt1093 hInt1096 hInt1094 hInt1095 hInt1097)
  have hBridge1099 : (q11RhoPQ 6) = ((((pinnedMassUnits.getD 6 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1100 : (q11RhoPQ 6) = N3.frac (93749999999) (93750000000) := hBridge1099.trans hBridge1098
  have hInt1101 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-591513917387774734906063442979 : Int) * 10106585422986498123283981926400 - (-130422473867666544467599124281 : Int) * 20213170845972996246567963852800) * (20213170845972996246567963852800 : Int) = (-330668969652441645970865194417 : Int) * 20213170845972996246567963852800 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi))) = N3.frac (-330668969652441645970865194417) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (101065854229864981232839819264 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-591513916605237795784828961341 : Int) * 101065854229864981232839819264 - (-1304224859451241250533463651 : Int) * 20213170845972996246567963852800) * (20213170845972996246567963852800 : Int) = (-330668944714989545678136231141 : Int) * 20213170845972996246567963852800 * 101065854229864981232839819264 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo))) = N3.frac (-330668944714989545678136231141) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (1894984766809968398115746611200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-330668969652441645970865194417 : Int) * (1894984766809968398115746611200000000000000 : Int) = (-31000215904585735340116170330622884805583 : Int) * 93750000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)))) = N3.frac (-31000215904585735340116170330622884805583) (1894984766809968398115746611200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (631661588936656132705248870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-330668944714989545678136231141 : Int) * (631661588936656132705248870400000000000000 : Int) = (-10333404522233200320870094041263537922953 : Int) * 93750000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)))) = N3.frac (-10333404522233200320870094041263537922953) (631661588936656132705248870400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (1515987813447974718492597288960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (1894984766809968398115746611200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (7579939067239873592462986444800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-124629654855412573125944272006258775384107 : Int) * 1894984766809968398115746611200000000000000 + (-31000215904585735340116170330622884805583 : Int) * 1515987813447974718492597288960000000000000) * (7579939067239873592462986444800000000000000 : Int) = (-747149137895405806990186041353785416142867 : Int) * 1515987813447974718492597288960000000000000 * 1894984766809968398115746611200000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi))))) = N3.frac (-747149137895405806990186041353785416142867) (7579939067239873592462986444800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (631661588936656132705248870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (378996953361993679623149322240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-77893534246389633978970650385381662542263 : Int) * 631661588936656132705248870400000000000000 + (-10333404522233200320870094041263537922953 : Int) * 947492383404984199057873305600000000000000) * (378996953361993679623149322240000000000000 : Int) = (-37357456411895773784110316578910787770677 : Int) * 947492383404984199057873305600000000000000 * 631661588936656132705248870400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo))))) = N3.frac (-37357456411895773784110316578910787770677) (378996953361993679623149322240000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
  have hBridge1135 : (374999999996 : Rat) = N3.frac (374999999996) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (374999999996 : Int)
  have hBridge1136 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = (374999999996 : Rat) := by rfl
  have hBridge1137 : ((pinnedMassUnits.getD 7 0 : Nat) : Rat) = N3.frac (374999999996) (1) := hBridge1136.trans hBridge1135
  have hInt1138 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1139 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1140 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1141 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1142 : (374999999996 : Int) * 1 * (750000000000 : Int) = (93749999999 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1143 : (((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (93749999999) (750000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1137 hBridge771).trans (N3.div hInt1138 hInt1141 hInt1139 hInt1140 hInt1142)
  have hInt1144 : (750000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1145 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt1146 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1147 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1148 : (93749999999 : Int) * 8 * (93750000000 : Int) = (93749999999 : Int) * 750000000000 * (1 : Int) := by decide +kernel
  have hBridge1149 : ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) = N3.frac (93749999999) (93750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1143 hBridge777).trans (N3.div hInt1144 hInt1147 hInt1145 hInt1146 hInt1148)
  have hBridge1150 : (q11RhoPQ 7) = ((((pinnedMassUnits.getD 7 0 : Nat) : Rat) / (denominator : Rat)) / ((1 : Rat) / (8 : Rat))) := by rfl
  have hBridge1151 : (q11RhoPQ 7) = N3.frac (93749999999) (93750000000) := hBridge1150.trans hBridge1149
  have hInt1152 : (101065854229864981232839819264 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-1304224859451241250533463651 : Int) * 10106585422986498123283981926400 - (-94854109720960886432810120737 : Int) * 101065854229864981232839819264) * (10106585422986498123283981926400 : Int) = (-35568376224163238620536244363 : Int) * 101065854229864981232839819264 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))) = N3.frac (-35568376224163238620536244363) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (404263416919459924931359277056 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-130422473867666544467599124281 : Int) * 2526646355746624530820995481600 - (-23713527437615443908340590389 : Int) * 10106585422986498123283981926400) * (404263416919459924931359277056 : Int) = (-1422734564688190753369470509 : Int) * 10106585422986498123283981926400 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))) = N3.frac (-1422734564688190753369470509) (404263416919459924931359277056) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (-35568376224163238620536244363 : Int) * (947492383404984199057873305600000000000000 : Int) = (-3334535270979735244451109670410713755637 : Int) * 93750000000 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi)))) = N3.frac (-3334535270979735244451109670410713755637) (947492383404984199057873305600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (404263416919459924931359277056 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (37899695336199367962314932224000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (-1422734564688190753369470509 : Int) * (37899695336199367962314932224000000000000 : Int) = (-133381365438095148563699669465380529491 : Int) * 93750000000 * 404263416919459924931359277056 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo)))) = N3.frac (-133381365438095148563699669465380529491) (37899695336199367962314932224000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (7579939067239873592462986444800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (947492383404984199057873305600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (7579939067239873592462986444800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-747149137895405806990186041353785416142867 : Int) * 947492383404984199057873305600000000000000 + (-3334535270979735244451109670410713755637 : Int) * 7579939067239873592462986444800000000000000) * (7579939067239873592462986444800000000000000 : Int) = (-773825420063243688945794918717071126187963 : Int) * 7579939067239873592462986444800000000000000 * 947492383404984199057873305600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))))) = N3.frac (-773825420063243688945794918717071126187963) (7579939067239873592462986444800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (378996953361993679623149322240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (37899695336199367962314932224000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (378996953361993679623149322240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-37357456411895773784110316578910787770677 : Int) * 37899695336199367962314932224000000000000 + (-133381365438095148563699669465380529491 : Int) * 378996953361993679623149322240000000000000) * (378996953361993679623149322240000000000000 : Int) = (-38691270066276725269747313273564593065587 : Int) * 378996953361993679623149322240000000000000 * 37899695336199367962314932224000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))))) = N3.frac (-38691270066276725269747313273564593065587) (378996953361993679623149322240000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
  have hBridge1186 : (2334546252656 : Rat) = N3.frac (2334546252656) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2334546252656 : Int)
  have hBridge1187 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = (2334546252656 : Rat) := by rfl
  have hBridge1188 : ((frequencyMassUnits.getD 0 0 : Nat) : Rat) = N3.frac (2334546252656) (1) := hBridge1187.trans hBridge1186
  have hInt1189 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1190 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1191 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1192 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1193 : (2334546252656 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1194 : (((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1188 hBridge771).trans (N3.div hInt1189 hInt1192 hInt1190 hInt1191 hInt1193)
  have hInt1195 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1196 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1197 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1198 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1199 : (145909140791 : Int) * 1 * (187500000000 : Int) = (145909140791 : Int) * 187500000000 * (1 : Int) := by decide +kernel
  have hBridge1200 : ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (145909140791) (187500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1194 hBridge2).trans (N3.div hInt1195 hInt1198 hInt1196 hInt1197 hInt1199)
  have hBridge1201 : (q11RhoFQ 0) = ((((frequencyMassUnits.getD 0 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1202 : (q11RhoFQ 0) = N3.frac (145909140791) (187500000000) := hBridge1201.trans hBridge1200
  have hInt1203 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-2279397137914509635305979606241 : Int) * 4042634169194599249313592770560 - (-2281347979367867614055467303313 : Int) * 2526646355746624530820995481600) * (20213170845972996246567963852800 : Int) = (-6828437206476739012170500333363 : Int) * 2526646355746624530820995481600 * 4042634169194599249313592770560 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi))) = N3.frac (-6828437206476739012170500333363) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-1823517706347360411838988736829 : Int) * 20213170845972996246567963852800 - (-11406739911774661259242325998203 : Int) * 2021317084597299624656796385280) * (20213170845972996246567963852800 : Int) = (-6828437151698942859147561370087 : Int) * 2021317084597299624656796385280 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo))) = N3.frac (-6828437151698942859147561370087) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-6828437206476739012170500333363 : Int) * (3789969533619936796231493222400000000000000 : Int) = (-996331405742317249593347795637574401510133 : Int) * 187500000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)))) = N3.frac (-996331405742317249593347795637574401510133) (3789969533619936796231493222400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-6828437151698942859147561370087 : Int) * (3789969533619936796231493222400000000000000 : Int) = (-996331397749736078481225614192336938918817 : Int) * 187500000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)))) = N3.frac (-996331397749736078481225614192336938918817) (3789969533619936796231493222400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 3789969533619936796231493222400000000000000 + (-996331405742317249593347795637574401510133 : Int) * 1) * (3789969533619936796231493222400000000000000 : Int) = (-996331405742317249593347795637574401510133 : Int) * 1 * 3789969533619936796231493222400000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi))))) = N3.frac (-996331405742317249593347795637574401510133) (3789969533619936796231493222400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 3789969533619936796231493222400000000000000 + (-996331397749736078481225614192336938918817 : Int) * 1) * (3789969533619936796231493222400000000000000 : Int) = (-996331397749736078481225614192336938918817 : Int) * 1 * 3789969533619936796231493222400000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo))))) = N3.frac (-996331397749736078481225614192336938918817) (3789969533619936796231493222400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
  have hBridge1237 : (652078675810 : Rat) = N3.frac (652078675810) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (652078675810 : Int)
  have hBridge1238 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = (652078675810 : Rat) := by rfl
  have hBridge1239 : ((frequencyMassUnits.getD 1 0 : Nat) : Rat) = N3.frac (652078675810) (1) := hBridge1238.trans hBridge1237
  have hInt1240 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1241 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1242 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1243 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1244 : (652078675810 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1245 : (((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1239 hBridge771).trans (N3.div hInt1240 hInt1243 hInt1241 hInt1242 hInt1244)
  have hInt1246 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1247 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1248 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1249 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1250 : (65207867581 : Int) * 1 * (300000000000 : Int) = (65207867581 : Int) * 300000000000 * (1 : Int) := by decide +kernel
  have hBridge1251 : ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (65207867581) (300000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1245 hBridge2).trans (N3.div hInt1246 hInt1249 hInt1247 hInt1248 hInt1250)
  have hBridge1252 : (q11RhoFQ 1) = ((((frequencyMassUnits.getD 1 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1253 : (q11RhoFQ 1) = N3.frac (65207867581) (300000000000) := hBridge1252.trans hBridge1251
  have hInt1254 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (2021317084597299624656796385280 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-23786375158694942559251192854791 : Int) * 2021317084597299624656796385280 - (-1823517706347360411838988736829 : Int) * 20213170845972996246567963852800) * (20213170845972996246567963852800 : Int) = (-5551198095221338440861305486501 : Int) * 20213170845972996246567963852800 * 2021317084597299624656796385280 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi))) = N3.frac (-5551198095221338440861305486501) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (808526833838919849862718554112 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-23786375158657866088750698373153 : Int) * 2526646355746624530820995481600 - (-2279397137914509635305979606241 : Int) * 20213170845972996246567963852800) * (808526833838919849862718554112 : Int) = (-222047922213671560252114460929 : Int) * 20213170845972996246567963852800 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo))) = N3.frac (-222047922213671560252114460929) (808526833838919849862718554112) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (6063951253791898873970389155840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-5551198095221338440861305486501 : Int) * (6063951253791898873970389155840000000000000 : Int) = (-361981790309092465937269007750545991024081 : Int) * 300000000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)))) = N3.frac (-361981790309092465937269007750545991024081) (6063951253791898873970389155840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (808526833838919849862718554112 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (242558050151675954958815566233600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-222047922213671560252114460929 : Int) * (242558050151675954958815566233600000000000 : Int) = (-14479271508345283488745542743513430242749 : Int) * 300000000000 * 808526833838919849862718554112 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)))) = N3.frac (-14479271508345283488745542743513430242749) (242558050151675954958815566233600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (6063951253791898873970389155840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (10106585422986498123283981926400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-996331405742317249593347795637574401510133 : Int) * 6063951253791898873970389155840000000000000 + (-361981790309092465937269007750545991024081 : Int) * 3789969533619936796231493222400000000000000) * (10106585422986498123283981926400000000000000 : Int) = (-3260186732494666775477709134617775055733823 : Int) * 3789969533619936796231493222400000000000000 * 6063951253791898873970389155840000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi))))) = N3.frac (-3260186732494666775477709134617775055733823) (10106585422986498123283981926400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (242558050151675954958815566233600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (10106585422986498123283981926400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-996331397749736078481225614192336938918817 : Int) * 242558050151675954958815566233600000000000 + (-14479271508345283488745542743513430242749 : Int) * 3789969533619936796231493222400000000000000) * (10106585422986498123283981926400000000000000 : Int) = (-3260186706847016354647665918825958097231387 : Int) * 3789969533619936796231493222400000000000000 * 242558050151675954958815566233600000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo))))) = N3.frac (-3260186706847016354647665918825958097231387) (10106585422986498123283981926400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
  have hBridge1288 : (13375071534 : Rat) = N3.frac (13375071534) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13375071534 : Int)
  have hBridge1289 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = (13375071534 : Rat) := by rfl
  have hBridge1290 : ((frequencyMassUnits.getD 2 0 : Nat) : Rat) = N3.frac (13375071534) (1) := hBridge1289.trans hBridge1288
  have hInt1291 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1292 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1293 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1294 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1295 : (13375071534 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1296 : (((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1290 hBridge771).trans (N3.div hInt1291 hInt1294 hInt1292 hInt1293 hInt1295)
  have hInt1297 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1298 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1299 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1300 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1301 : (2229178589 : Int) * 1 * (500000000000 : Int) = (2229178589 : Int) * 500000000000 * (1 : Int) := by decide +kernel
  have hBridge1302 : ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (2229178589) (500000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1296 hBridge2).trans (N3.div hInt1297 hInt1300 hInt1298 hInt1299 hInt1301)
  have hBridge1303 : (q11RhoFQ 2) = ((((frequencyMassUnits.getD 2 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1304 : (q11RhoFQ 2) = N3.frac (2229178589) (500000000000) := hBridge1303.trans hBridge1302
  have hInt1305 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-28380111206065499642132150737111 : Int) * 20213170845972996246567963852800 - (-23786375158657866088750698373153 : Int) * 20213170845972996246567963852800) * (10106585422986498123283981926400 : Int) = (-2296868023703816776690726181979 : Int) * 20213170845972996246567963852800 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi))) = N3.frac (-2296868023703816776690726181979) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-28380111206028423171631656255473 : Int) * 20213170845972996246567963852800 - (-23786375158694942559251192854791 : Int) * 20213170845972996246567963852800) * (10106585422986498123283981926400 : Int) = (-2296868023666740306190231700341 : Int) * 20213170845972996246567963852800 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo))) = N3.frac (-2296868023666740306190231700341) (10106585422986498123283981926400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (5053292711493249061641990963200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-2296868023703816776690726181979 : Int) * (5053292711493249061641990963200000000000000 : Int) = (-5120129020199292836177961079729304447631 : Int) * 500000000000 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)))) = N3.frac (-5120129020199292836177961079729304447631) (5053292711493249061641990963200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (5053292711493249061641990963200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-2296868023666740306190231700341 : Int) * (5053292711493249061641990963200000000000000 : Int) = (-5120129020116642761982568667349221198849 : Int) * 500000000000 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)))) = N3.frac (-5120129020116642761982568667349221198849) (5053292711493249061641990963200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (10106585422986498123283981926400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (5053292711493249061641990963200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (2021317084597299624656796385280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-3260186732494666775477709134617775055733823 : Int) * 5053292711493249061641990963200000000000000 + (-5120129020199292836177961079729304447631 : Int) * 10106585422986498123283981926400000000000000) * (2021317084597299624656796385280000000000000 : Int) = (-654085398107013072230013011355446732925817 : Int) * 10106585422986498123283981926400000000000000 * 5053292711493249061641990963200000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi))))) = N3.frac (-654085398107013072230013011355446732925817) (2021317084597299624656796385280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (10106585422986498123283981926400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (5053292711493249061641990963200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (2021317084597299624656796385280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-3260186706847016354647665918825958097231387 : Int) * 5053292711493249061641990963200000000000000 + (-5120129020116642761982568667349221198849 : Int) * 10106585422986498123283981926400000000000000) * (2021317084597299624656796385280000000000000 : Int) = (-654085392977449928034326211232131307925817 : Int) * 10106585422986498123283981926400000000000000 * 5053292711493249061641990963200000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo))))) = N3.frac (-654085392977449928034326211232131307925817) (2021317084597299624656796385280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
  have hBridge1339 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge1340 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = (0 : Rat) := by rfl
  have hBridge1341 : ((frequencyMassUnits.getD 3 0 : Nat) : Rat) = N3.frac (0) (1) := hBridge1340.trans hBridge1339
  have hInt1342 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1343 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1344 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1345 : (3000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1346 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (3000000000000 : Int) := by decide +kernel
  have hBridge1347 : (((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1341 hBridge771).trans (N3.div hInt1342 hInt1345 hInt1343 hInt1344 hInt1346)
  have hInt1348 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1349 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1350 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1351 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1352 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge1353 : ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1347 hBridge2).trans (N3.div hInt1348 hInt1351 hInt1349 hInt1350 hInt1352)
  have hBridge1354 : (q11RhoFQ 3) = ((((frequencyMassUnits.getD 3 0 : Nat) : Rat) / (denominator : Rat)) / (1 : Rat)) := by rfl
  have hBridge1355 : (q11RhoFQ 3) = N3.frac (0) (1) := hBridge1354.trans hBridge1353
  have hInt1356 : (252664635574662453082099548160 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-403428511385659953228413139673 : Int) * 20213170845972996246567963852800 - (-28380111206028423171631656255473 : Int) * 252664635574662453082099548160) * (20213170845972996246567963852800 : Int) = (-3894169704824373086641394918367 : Int) * 252664635574662453082099548160 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi))) = N3.frac (-3894169704824373086641394918367) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-16137140455407859893886278346101 : Int) * 20213170845972996246567963852800 - (-28380111206065499642132150737111 : Int) * 10106585422986498123283981926400) * (20213170845972996246567963852800 : Int) = (-3894169704750220145640405955091 : Int) * 10106585422986498123283981926400 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo))) = N3.frac (-3894169704750220145640405955091) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-3894169704824373086641394918367 : Int) * (1 : Int) = (0 : Int) * 1 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-3894169704750220145640405955091 : Int) * (1 : Int) = (0 : Int) * 1 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (2021317084597299624656796385280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (2021317084597299624656796385280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-654085398107013072230013011355446732925817 : Int) * 1 + (0 : Int) * 2021317084597299624656796385280000000000000) * (2021317084597299624656796385280000000000000 : Int) = (-654085398107013072230013011355446732925817 : Int) * 2021317084597299624656796385280000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi))))) = N3.frac (-654085398107013072230013011355446732925817) (2021317084597299624656796385280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (2021317084597299624656796385280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (2021317084597299624656796385280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-654085392977449928034326211232131307925817 : Int) * 1 + (0 : Int) * 2021317084597299624656796385280000000000000) * (2021317084597299624656796385280000000000000 : Int) = (-654085392977449928034326211232131307925817 : Int) * 2021317084597299624656796385280000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo))))) = N3.frac (-654085392977449928034326211232131307925817) (2021317084597299624656796385280000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (505329271149324906164199096320 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-2746567042302213782154666616997 : Int) * 10106585422986498123283981926400 - (-94854109720960886432810120737 : Int) * 10106585422986498123283981926400) * (505329271149324906164199096320 : Int) = (-132585646629062644786092824813 : Int) * 10106585422986498123283981926400 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))) = N3.frac (-132585646629062644786092824813) (505329271149324906164199096320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (2526646355746624530820995481600 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-1373283520801995500992754688089 : Int) * 2526646355746624530820995481600 - (-23713527437615443908340590389 : Int) * 5053292711493249061641990963200) * (5053292711493249061641990963200 : Int) = (-1325856465926764613176073507311 : Int) * 5053292711493249061641990963200 * 2526646355746624530820995481600 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))) = N3.frac (-1325856465926764613176073507311) (5053292711493249061641990963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (50532927114932490616419909632 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-3749355773339520798664548089597 : Int) * 10106585422986498123283981926400 - (-3163694781962883660250026676597 : Int) * 10106585422986498123283981926400) * (50532927114932490616419909632 : Int) = (-2928304956883185692072607065 : Int) * 10106585422986498123283981926400 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi))) = N3.frac (-2928304956883185692072607065) (50532927114932490616419909632) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (1263323177873312265410497740800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-1874677886657750618219574174389 : Int) * 1263323177873312265410497740800 - (-395461847762066220247309552177 : Int) * 5053292711493249061641990963200) * (5053292711493249061641990963200 : Int) = (-292830495609485737230335965681 : Int) * 5053292711493249061641990963200 * 1263323177873312265410497740800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo))) = N3.frac (-292830495609485737230335965681) (5053292711493249061641990963200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (505329271149324906164199096320 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (50532927114932490616419909632 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (505329271149324906164199096320 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-132585646629062644786092824813 : Int) * 50532927114932490616419909632 + (-2928304956883185692072607065 : Int) * 505329271149324906164199096320) * (505329271149324906164199096320 : Int) = (-161868696197894501706818895463 : Int) * 505329271149324906164199096320 * 50532927114932490616419909632 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi)))) = N3.frac (-161868696197894501706818895463) (505329271149324906164199096320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (157915397234164033176312217600 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-1325856465926764613176073507311 : Int) * 5053292711493249061641990963200 + (-292830495609485737230335965681 : Int) * 5053292711493249061641990963200) * (157915397234164033176312217600 : Int) = (-50583967548007823450200296031 : Int) * 5053292711493249061641990963200 * 5053292711493249061641990963200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo)))) = N3.frac (-50583967548007823450200296031) (157915397234164033176312217600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (120479886805850245038080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-109626539503050000 : Int) * (157148464642155793327314923 : Int) * (120479886805850245038080000000000000000 : Int) = (-344552847338738965190186020096945380303 : Int) * 91918858952217289 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G000082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-344552847338738965190186020096945380303) (120479886805850245038080000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (91918858952217289 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (963839094446801960304640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-109626539503050000 : Int) * (1257187716482548928405104471 : Int) * (963839094446801960304640000000000000000 : Int) = (-2756422777274467473915132630466873462731 : Int) * 91918858952217289 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G000082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-2756422777274467473915132630466873462731) (963839094446801960304640000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (5053292711493249061641990963200 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-11406739911774661259242325998203 : Int) * 5053292711493249061641990963200 - (-1874677886657750618219574174389 : Int) * 20213170845972996246567963852800) * (20213170845972996246567963852800 : Int) = (-3908028365143658786364029300647 : Int) * 20213170845972996246567963852800 * 5053292711493249061641990963200 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi))) = N3.frac (-3908028365143658786364029300647) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (4042634169194599249313592770560 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (10106585422986498123283981926400 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-2281347979367867614055467303313 : Int) * 10106585422986498123283981926400 - (-3749355773339520798664548089597 : Int) * 4042634169194599249313592770560) * (20213170845972996246567963852800 : Int) = (-3908028350160296472948240337371 : Int) * 4042634169194599249313592770560 * 10106585422986498123283981926400 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo))) = N3.frac (-3908028350160296472948240337371) (20213170845972996246567963852800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (120479886805850245038080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-344552847338738965190186020096945380303 : Int) * 20213170845972996246567963852800 + (-3908028365143658786364029300647 : Int) * 120479886805850245038080000000000000000) * (123371404089190650918993920000000000000000 : Int) = (-376674827864466227126991874353728856539647 : Int) * 120479886805850245038080000000000000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)))) = N3.frac (-376674827864466227126991874353728856539647) (123371404089190650918993920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (963839094446801960304640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (20213170845972996246567963852800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-2756422777274467473915132630466873462731 : Int) * 20213170845972996246567963852800 + (-3908028350160296472948240337371 : Int) * 963839094446801960304640000000000000000) * (123371404089190650918993920000000000000000 : Int) = (-376674827589278177438408951415158973151443 : Int) * 963839094446801960304640000000000000000 * 20213170845972996246567963852800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)))) = N3.frac (-376674827589278177438408951415158973151443) (123371404089190650918993920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-376674827864466227126991874353728856539647 : Int) * 1 + (0 : Int) * 123371404089190650918993920000000000000000) * (123371404089190650918993920000000000000000 : Int) = (-376674827864466227126991874353728856539647 : Int) * 123371404089190650918993920000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)))) + (0 : Rat)) = N3.frac (-376674827864466227126991874353728856539647) (123371404089190650918993920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-376674827589278177438408951415158973151443 : Int) * 1 + (0 : Int) * 123371404089190650918993920000000000000000) * (123371404089190650918993920000000000000000 : Int) = (-376674827589278177438408951415158973151443 : Int) * 123371404089190650918993920000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)))) + (0 : Rat)) = N3.frac (-376674827589278177438408951415158973151443) (123371404089190650918993920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (505329271149324906164199096320 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-161868696197894501706818895463 : Int) * 123371404089190650918993920000000000000000 - (-376674827589278177438408951415158973151443 : Int) * 505329271149324906164199096320) * (123371404089190650918993920000000000000000 : Int) = (337156102931589090107642619515012488776443 : Int) * 505329271149324906164199096320 * 123371404089190650918993920000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)))) + (0 : Rat))) = N3.frac (337156102931589090107642619515012488776443) (123371404089190650918993920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (157915397234164033176312217600 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-50583967548007823450200296031 : Int) * 123371404089190650918993920000000000000000 - (-376674827864466227126991874353728856539647 : Int) * 157915397234164033176312217600) * (123371404089190650918993920000000000000000 : Int) = (337156103217585115056522893079510106539647 : Int) * 157915397234164033176312217600 * 123371404089190650918993920000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)))) + (0 : Rat))) = N3.frac (337156103217585115056522893079510106539647) (123371404089190650918993920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (7579939067239873592462986444800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-773825420063243688945794918717071126187963 : Int) * (3789969533619936796231493222400000000000000 : Int) = (-773825420063243688945794918717071126187963 : Int) * 1 * 7579939067239873592462986444800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi)))))) = N3.frac (-773825420063243688945794918717071126187963) (3789969533619936796231493222400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (378996953361993679623149322240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (189498476680996839811574661120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-38691270066276725269747313273564593065587 : Int) * (189498476680996839811574661120000000000000 : Int) = (-38691270066276725269747313273564593065587 : Int) * 1 * 378996953361993679623149322240000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo)))))) = N3.frac (-38691270066276725269747313273564593065587) (189498476680996839811574661120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (189498476680996839811574661120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (23687309585124604976446832640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((337156102931589090107642619515012488776443 : Int) * 189498476680996839811574661120000000000000 - (-38691270066276725269747313273564593065587 : Int) * 123371404089190650918993920000000000000000) * (23687309585124604976446832640000000000000000 : Int) = (69570380521149695959385797106077971978275431 : Int) * 123371404089190650918993920000000000000000 * 189498476680996839811574661120000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))))))) = N3.frac (69570380521149695959385797106077971978275431) (23687309585124604976446832640000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (123371404089190650918993920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (3789969533619936796231493222400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (94749238340498419905787330560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((337156103217585115056522893079510106539647 : Int) * 3789969533619936796231493222400000000000000 - (-773825420063243688945794918717071126187963 : Int) * 123371404089190650918993920000000000000000) * (94749238340498419905787330560000000000000000 : Int) = (278281522772686460587054454852990539977147971 : Int) * 123371404089190650918993920000000000000000 * 3789969533619936796231493222400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))))))) = N3.frac (278281522772686460587054454852990539977147971) (94749238340498419905787330560000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (23687309585124604976446832640000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (2021317084597299624656796385280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((69570380521149695959385797106077971978275431 : Int) * 2021317084597299624656796385280000000000000 - (-654085392977449928034326211232131307925817 : Int) * 23687309585124604976446832640000000000000000) * (757993906723987359246298644480000000000000000 : Int) = (2471534199043333993713217836606544343776995167 : Int) * 23687309585124604976446832640000000000000000 * 2021317084597299624656796385280000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)))))) = N3.frac (2471534199043333993713217836606544343776995167) (757993906723987359246298644480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (94749238340498419905787330560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (2021317084597299624656796385280000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((278281522772686460587054454852990539977147971 : Int) * 2021317084597299624656796385280000000000000 - (-654085398107013072230013011355446732925817 : Int) * 94749238340498419905787330560000000000000000) * (757993906723987359246298644480000000000000000 : Int) = (2471534206471621586782690518082216844664365143 : Int) * 94749238340498419905787330560000000000000000 * 2021317084597299624656796385280000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)))))) = N3.frac (2471534206471621586782690518082216844664365143) (757993906723987359246298644480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (111979553497 : Int) * (137438953472 : Int) = (111979553497 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G000082FS48.d.lo) = N3.frac (111979553497) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (223959107433 : Int) * (274877906944 : Int) = (223959107433 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G000082FS48.d.hi) = N3.frac (223959107433) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((2471534199043333993713217836606544343776995167 : Int) * 274877906944 - (223959107433 : Int) * 757993906723987359246298644480000000000000000) * (757993906723987359246298644480000000000000000 : Int) = (1853952230827381824491887562496544343776995167 : Int) * 757993906723987359246298644480000000000000000 * 274877906944 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G000082FS48.d.hi)) = N3.frac (1853952230827381824491887562496544343776995167) (757993906723987359246298644480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((2471534206471621586782690518082216844664365143 : Int) * 137438953472 - (111979553497 : Int) * 757993906723987359246298644480000000000000000) * (757993906723987359246298644480000000000000000 : Int) = (1853952239466240789962061940102216844664365143 : Int) * 757993906723987359246298644480000000000000000 * 137438953472 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G000082FS48.d.lo)) = N3.frac (1853952239466240789962061940102216844664365143) (757993906723987359246298644480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G000082D.lo = N3.frac (1853952230827381824491887562496544343776995167) (757993906723987359246298644480000000000000000) := by simp only [q11EdgeS005G000082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G000082D.hi = N3.frac (1853952239466240789962061940102216844664365143) (757993906723987359246298644480000000000000000) := by simp only [q11EdgeS005G000082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (1853952230827381824491887562496544343776995167 : Int) * 757993906723987359246298644480000000000000000 = (1853952230827381824491887562496544343776995167 : Int) * 757993906723987359246298644480000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.hi)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G000082FS48.d.hi)) = q11EdgeS005G000082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (757993906723987359246298644480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (1853952239466240789962061940102216844664365143 : Int) * 757993906723987359246298644480000000000000000 = (1853952239466240789962061940102216844664365143 : Int) * 757993906723987359246298644480000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E2.l.hi) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E2.a.lo)))) - (((q11EdgeS005G000082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * q11EdgeS005G000082E0.l.lo) + (q11EdgeS005G000082Yp * q11EdgeS005G000082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 0 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 5 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 6 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 7 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082PE.getD 8 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 0 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 1 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 2 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 4 dflt).l.hi) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G000082Xp * (q11EdgeS005G000082FE.getD 3 dflt).l.lo) + (q11EdgeS005G000082Yp * (q11EdgeS005G000082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G000082FS48.d.lo)) = q11EdgeS005G000082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G000082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G000082C q11LiteralS005G000082S = q11EdgeS005G000082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G000082C q11LiteralS005G000082S q11EdgeS005G000082X q11EdgeS005G000082Y q11EdgeS005G000082PE q11EdgeS005G000082FE q11EdgeS005G000082E0 q11EdgeS005G000082E2 q11LiteralS005G000082FS48 q11EdgeS005G000082W
    q11EdgeS005G000082X_exact q11EdgeS005G000082Y_exact q11EdgeS005G000082PE_exact q11EdgeS005G000082FE_exact q11EdgeS005G000082E0_exact q11EdgeS005G000082E2_exact q11LiteralS005G000082FS48_exact q11EdgeS005G000082WCore_exact
theorem q11EdgeS005G000082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G000082C q11LiteralS005G000082S = (q11EdgeS005G000082W, q11EdgeS005G000082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G000082C q11LiteralS005G000082S q11EdgeS005G000082X q11EdgeS005G000082Y q11EdgeS005G000082Xp q11EdgeS005G000082Yp q11EdgeS005G000082PE q11EdgeS005G000082FE q11EdgeS005G000082E0 q11EdgeS005G000082E2 q11LiteralS005G000082FS48 q11EdgeS005G000082W q11EdgeS005G000082D
    q11EdgeS005G000082X_exact q11EdgeS005G000082Y_exact q11EdgeS005G000082Xp_exact q11EdgeS005G000082Yp_exact q11EdgeS005G000082PE_exact q11EdgeS005G000082FE_exact q11EdgeS005G000082E0_exact q11EdgeS005G000082E2_exact q11LiteralS005G000082FS48_exact q11EdgeS005G000082WCore_exact q11EdgeS005G000082DCore_exact
def q11EdgeS005G000082TAtanMagnitude : Rat := ((171519267 : Rat) / 250000000)
def q11EdgeS005G000082TAtanReduced : Rat := ((171519267 : Rat) / 250000000)
def q11EdgeS005G000082TAtanRatio : Rat := ((-63922932 : Rat) / 1514557801)
def q11EdgeS005G000082TAtanDown : Rat := ((-46405628739 : Rat) / 1099511627776)
def q11EdgeS005G000082TAtanUp : Rat := ((-23202814369 : Rat) / 549755813888)
def q11EdgeS005G000082TAtanIndex : Nat := 3
theorem q11EdgeS005G000082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G000082T = q11EdgeS005G000082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G000082T = N3.frac (171519267) (250000000) := by simp only [q11LiteralS005G000082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 250000000 ≤ (171519267 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G000082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G000082TAtanMagnitude = N3.frac (171519267) (250000000) := by simp only [q11EdgeS005G000082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (171519267 : Int) * 250000000 = (171519267 : Int) * 250000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G000082T = q11EdgeS005G000082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G000082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G000082TAtanMagnitude = q11EdgeS005G000082TAtanReduced := by
  have hBridge1 : q11EdgeS005G000082TAtanMagnitude = N3.frac (171519267) (250000000) := by simp only [q11EdgeS005G000082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G000082TAtanReduced = N3.frac (171519267) (250000000) := by simp only [q11EdgeS005G000082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (250000000 : Int) := by decide +kernel
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : (171519267 : Int) * 1 ≤ (1 : Int) * 250000000 := by decide +kernel
  have hBridge7 : q11EdgeS005G000082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS005G000082TAtanMagnitude) = q11EdgeS005G000082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS005G000082TAtanMagnitude) = N3.frac (171519267) (250000000) := hBridge8.trans hBridge1
  have hInt10 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (171519267 : Int) * 250000000 = (171519267 : Int) * 250000000 := by decide +kernel
  have hBridge13 : (q11AtanPArg082 q11EdgeS005G000082TAtanMagnitude) = q11EdgeS005G000082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G000082TAtanIndex_exact : atIdx q11EdgeS005G000082TAtanReduced = q11EdgeS005G000082TAtanIndex := by
  have hBridge1 : q11EdgeS005G000082TAtanReduced = N3.frac (171519267) (250000000) := by simp only [q11EdgeS005G000082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hBridge10 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge17 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge19 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge25 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge19).trans (N3.div hInt20 hInt23 hInt21 hInt22 hInt24)
  have hInt26 : 0 < (8 : Int) := by decide +kernel
  have hInt27 : 0 < (250000000 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 250000000 ≤ (171519267 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (250000000 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 250000000 ≤ (171519267 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 250000000 ≤ (171519267 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G000082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G000082TAtanIndex]
theorem q11EdgeS005G000082TAtanRatio_exact : (q11EdgeS005G000082TAtanReduced - (q11EdgeS005G000082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G000082TAtanReduced * ((q11EdgeS005G000082TAtanIndex : Rat) / 4)) = q11EdgeS005G000082TAtanRatio := by
  have hBridge1 : q11EdgeS005G000082TAtanReduced = N3.frac (171519267) (250000000) := by simp only [q11EdgeS005G000082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G000082TAtanRatio = N3.frac (-63922932) (1514557801) := by simp only [q11EdgeS005G000082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G000082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G000082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G000082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G000082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((171519267 : Int) * 4 - (3 : Int) * 250000000) * (250000000 : Int) = (-15980733 : Int) * 250000000 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G000082TAtanReduced - ((q11EdgeS005G000082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-15980733) (250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (171519267 : Int) * (3 : Int) * (1000000000 : Int) = (514557801 : Int) * 250000000 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G000082TAtanReduced * ((q11EdgeS005G000082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (514557801) (1000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1000000000 + (514557801 : Int) * 1) * (1000000000 : Int) = (1514557801 : Int) * 1 * 1000000000 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G000082TAtanReduced * ((q11EdgeS005G000082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1514557801) (1000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1514557801 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1514557801 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-15980733 : Int) * 1000000000 * (1514557801 : Int) = (-63922932 : Int) * 250000000 * (1514557801 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G000082TAtanReduced - ((q11EdgeS005G000082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082TAtanReduced * ((q11EdgeS005G000082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-63922932) (1514557801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1514557801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1514557801 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-63922932 : Int) * 1514557801 = (-63922932 : Int) * 1514557801 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G000082TAtanReduced - ((q11EdgeS005G000082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G000082TAtanReduced * ((q11EdgeS005G000082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G000082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G000082TAtanDown_exact : rdn q11EdgeS005G000082TAtanRatio = q11EdgeS005G000082TAtanDown := by
  have hBridge1 : q11EdgeS005G000082TAtanRatio = N3.frac (-63922932) (1514557801) := by simp only [q11EdgeS005G000082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1514557801 : Nat) := by decide +kernel
  have hInt3 : (-46405628739 : Int) * 1514557801 ≤ (-63922932 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-63922932 : Int) * 1099511627776 < ((-46405628739 : Int)+1) * 1514557801 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G000082TAtanRatio * (1099511627776 : Rat)⌋ = (-46405628739 : Int) := N3.floor_mul (-46405628739 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G000082TAtanRatio) = N3.frac (-46405628739) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-46405628739 : Int) * 1099511627776 = (-46405628739 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G000082TAtanRatio) = q11EdgeS005G000082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G000082TAtanUp_exact : rup q11EdgeS005G000082TAtanRatio = q11EdgeS005G000082TAtanUp := by
  have hBridge1 : q11EdgeS005G000082TAtanRatio = N3.frac (-63922932) (1514557801) := by simp only [q11EdgeS005G000082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G000082TAtanRatio) = N3.frac (63922932) (1514557801) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-63922932) (1514557801))
  have hInt3 : 0 < (1514557801 : Nat) := by decide +kernel
  have hInt4 : (46405628738 : Int) * 1514557801 ≤ (63922932 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (63922932 : Int) * 1099511627776 < ((46405628738 : Int)+1) * 1514557801 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G000082TAtanRatio) * (1099511627776 : Rat)⌋ = (46405628738 : Int) := N3.floor_mul (46405628738 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G000082TAtanRatio) = N3.frac (-46405628738) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G000082TAtanUp = N3.frac (-23202814369) (549755813888) := by simp only [q11EdgeS005G000082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-46405628738 : Int) * 549755813888 = (-23202814369 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G000082TAtanRatio) = q11EdgeS005G000082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G000082TAtanH0 : Rat := ((993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G000082TAtanH1 : Rat := ((821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G000082TAtanH2 : Rat := ((135874360975517885824582412980769127173878351869364586054185731617604261077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G000082TAtanH3 : Rat := ((16054276935864083923482133885368724056440472206135 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G000082TAtanH4 : Rat := ((13278802674352963797196847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G000082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G000082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G000082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G000082TAtanP1 : Rat := ((2153482378661902730121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G000082TAtanP2 : Rat := ((4637486355207326614969441839617633360674641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G000082TAtanP3 : Rat := ((9986745147223991281237699061542494640908193725139651156311561561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G000082TAtanP4 : Rat := ((21506279694734134720941234871660433440138409903172559311772967471627849175702660478881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G000082TAtanP5 : Rat := ((46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G000082TAtanP6 : Rat := ((99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G000082TAtanH6_exact : hsum (-q11EdgeS005G000082TAtanDown ^ 2) 6 0 = q11EdgeS005G000082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G000082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G000082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G000082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G000082TAtanH5_exact : hsum (-q11EdgeS005G000082TAtanDown ^ 2) 5 1 = q11EdgeS005G000082TAtanH5 := by
  have hBridge1 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (-2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G000082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-2153482378661902730121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH6)) = q11EdgeS005G000082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G000082TAtanDown ^ 2) 5 0 q11EdgeS005G000082TAtanH6 q11EdgeS005G000082TAtanH5
    q11EdgeS005G000082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_114f6a931327a5d5 : q11EdgeS005G000082TAtanH4 = N3.frac (13278802674352963797196847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanH4_exact : hsum (-q11EdgeS005G000082TAtanDown ^ 2) 4 2 = q11EdgeS005G000082TAtanH4 := by
  have hBridge1 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (-2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G000082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-2153482378661902730121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2153482378661902730121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH5) = N3.frac (-2153482378661902730121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2153482378661902730121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278802674352963797196847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH5)) = N3.frac (13278802674352963797196847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082TAtanH4 = N3.frac (13278802674352963797196847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_114f6a931327a5d5
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13278802674352963797196847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278802674352963797196847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH5)) = q11EdgeS005G000082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G000082TAtanDown ^ 2) 4 1 q11EdgeS005G000082TAtanH5 q11EdgeS005G000082TAtanH4
    q11EdgeS005G000082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_eaf674b8b137b87f : q11EdgeS005G000082TAtanH3 = N3.frac (16054276935864083923482133885368724056440472206135) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanH3_exact : hsum (-q11EdgeS005G000082TAtanDown ^ 2) 3 3 = q11EdgeS005G000082TAtanH3 := by
  have hBridge1 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (-2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082TAtanH4 = N3.frac (13278802674352963797196847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_114f6a931327a5d5
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-2153482378661902730121 : Int) * (13278802674352963797196847 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3177296396549739536914182072912737110683680943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH4) = N3.frac (-3177296396549739536914182072912737110683680943) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3177296396549739536914182072912737110683680943 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16054276935864083923482133885368724056440472206135 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH4)) = N3.frac (16054276935864083923482133885368724056440472206135) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082TAtanH3 = N3.frac (16054276935864083923482133885368724056440472206135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eaf674b8b137b87f
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (16054276935864083923482133885368724056440472206135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16054276935864083923482133885368724056440472206135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH4)) = q11EdgeS005G000082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G000082TAtanDown ^ 2) 3 2 q11EdgeS005G000082TAtanH4 q11EdgeS005G000082TAtanH3
    q11EdgeS005G000082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_177f2d9fcbec043a : q11EdgeS005G000082TAtanH2 = N3.frac (135874360975517885824582412980769127173878351869364586054185731617604261077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanH2_exact : hsum (-q11EdgeS005G000082TAtanDown ^ 2) 2 4 = q11EdgeS005G000082TAtanH2 := by
  have hBridge1 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (-2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082TAtanH3 = N3.frac (16054276935864083923482133885368724056440472206135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_eaf674b8b137b87f
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-2153482378661902730121 : Int) * (16054276935864083923482133885368724056440472206135 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-34572602483541510666298915287119708967581638011614744235589176385492335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH3) = N3.frac (-34572602483541510666298915287119708967581638011614744235589176385492335) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-34572602483541510666298915287119708967581638011614744235589176385492335 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135874360975517885824582412980769127173878351869364586054185731617604261077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH3)) = N3.frac (135874360975517885824582412980769127173878351869364586054185731617604261077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082TAtanH2 = N3.frac (135874360975517885824582412980769127173878351869364586054185731617604261077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_177f2d9fcbec043a
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135874360975517885824582412980769127173878351869364586054185731617604261077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135874360975517885824582412980769127173878351869364586054185731617604261077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH3)) = q11EdgeS005G000082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G000082TAtanDown ^ 2) 2 3 q11EdgeS005G000082TAtanH3 q11EdgeS005G000082TAtanH2
    q11EdgeS005G000082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f9266ee33fd9b1a0 : q11EdgeS005G000082TAtanH1 = N3.frac (821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanH1_exact : hsum (-q11EdgeS005G000082TAtanDown ^ 2) 1 5 = q11EdgeS005G000082TAtanH1 := by
  have hBridge1 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (-2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082TAtanH2 = N3.frac (135874360975517885824582412980769127173878351869364586054185731617604261077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_177f2d9fcbec043a
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-2153482378661902730121 : Int) * (135874360975517885824582412980769127173878351869364586054185731617604261077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-292603042072724267030195775031961832702120967413140324303225829628326789404326851098229155800317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH2) = N3.frac (-292603042072724267030195775031961832702120967413140324303225829628326789404326851098229155800317) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-292603042072724267030195775031961832702120967413140324303225829628326789404326851098229155800317 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH2)) = N3.frac (821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082TAtanH1 = N3.frac (821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9266ee33fd9b1a0
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH2)) = q11EdgeS005G000082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G000082TAtanDown ^ 2) 1 4 q11EdgeS005G000082TAtanH2 q11EdgeS005G000082TAtanH1
    q11EdgeS005G000082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_83eb83008723920c : q11EdgeS005G000082TAtanH0 = N3.frac (993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanH0_exact : hsum (-q11EdgeS005G000082TAtanDown ^ 2) 0 6 = q11EdgeS005G000082TAtanH0 := by
  have hBridge1 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (-2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G000082TAtanH1 = N3.frac (821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f9266ee33fd9b1a0
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-2153482378661902730121 : Int) * (821477199703332208920992769550181678623934878205071895456701341522669614057333631205545716003180809 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-589678891344550247002320614612523299123356433142311906476238436229969205162435764408244041867647911355821633265697815963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH1) = N3.frac (-589678891344550247002320614612523299123356433142311906476238436229969205162435764408244041867647911355821633265697815963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-589678891344550247002320614612523299123356433142311906476238436229969205162435764408244041867647911355821633265697815963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH1)) = N3.frac (993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G000082TAtanH0 = N3.frac (993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_83eb83008723920c
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G000082TAtanDown ^ 2)) * q11EdgeS005G000082TAtanH1)) = q11EdgeS005G000082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G000082TAtanDown ^ 2) 0 5 q11EdgeS005G000082TAtanH1 q11EdgeS005G000082TAtanH0
    q11EdgeS005G000082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G000082TAtanP0_exact : (q11EdgeS005G000082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G000082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G000082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G000082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_90524555ee05fdde : q11EdgeS005G000082TAtanP1 = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanP1_exact : (q11EdgeS005G000082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G000082TAtanP1 := by
  have hBridge1 : q11EdgeS005G000082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G000082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge9 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (2153482378661902730121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G000082TAtanP0 * (q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G000082TAtanP1 = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90524555ee05fdde
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2153482378661902730121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2153482378661902730121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082TAtanP0 * (q11EdgeS005G000082TAtanDown ^ 2)) = q11EdgeS005G000082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082TAtanDown ^ 2) 0 q11EdgeS005G000082TAtanP0 q11EdgeS005G000082TAtanP1 q11EdgeS005G000082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_2a3ab7365db3b74d : q11EdgeS005G000082TAtanP2 = N3.frac (4637486355207326614969441839617633360674641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanP2_exact : (q11EdgeS005G000082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G000082TAtanP2 := by
  have hBridge1 : q11EdgeS005G000082TAtanP1 = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_90524555ee05fdde
  have hBridge2 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge9 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2153482378661902730121 : Int) * (2153482378661902730121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4637486355207326614969441839617633360674641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G000082TAtanP1 * (q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (4637486355207326614969441839617633360674641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G000082TAtanP2 = N3.frac (4637486355207326614969441839617633360674641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a3ab7365db3b74d
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4637486355207326614969441839617633360674641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4637486355207326614969441839617633360674641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082TAtanP1 * (q11EdgeS005G000082TAtanDown ^ 2)) = q11EdgeS005G000082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082TAtanDown ^ 2) 1 q11EdgeS005G000082TAtanP1 q11EdgeS005G000082TAtanP2 q11EdgeS005G000082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_2870d88f4e7db765 : q11EdgeS005G000082TAtanP3 = N3.frac (9986745147223991281237699061542494640908193725139651156311561561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanP3_exact : (q11EdgeS005G000082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G000082TAtanP3 := by
  have hBridge1 : q11EdgeS005G000082TAtanP2 = N3.frac (4637486355207326614969441839617633360674641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a3ab7365db3b74d
  have hBridge2 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge9 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4637486355207326614969441839617633360674641 : Int) * (2153482378661902730121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9986745147223991281237699061542494640908193725139651156311561561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G000082TAtanP2 * (q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (9986745147223991281237699061542494640908193725139651156311561561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G000082TAtanP3 = N3.frac (9986745147223991281237699061542494640908193725139651156311561561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2870d88f4e7db765
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9986745147223991281237699061542494640908193725139651156311561561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9986745147223991281237699061542494640908193725139651156311561561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082TAtanP2 * (q11EdgeS005G000082TAtanDown ^ 2)) = q11EdgeS005G000082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082TAtanDown ^ 2) 2 q11EdgeS005G000082TAtanP2 q11EdgeS005G000082TAtanP3 q11EdgeS005G000082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_57ea4a00a0fc359c : q11EdgeS005G000082TAtanP4 = N3.frac (21506279694734134720941234871660433440138409903172559311772967471627849175702660478881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanP4_exact : (q11EdgeS005G000082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G000082TAtanP4 := by
  have hBridge1 : q11EdgeS005G000082TAtanP3 = N3.frac (9986745147223991281237699061542494640908193725139651156311561561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2870d88f4e7db765
  have hBridge2 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge9 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (9986745147223991281237699061542494640908193725139651156311561561 : Int) * (2153482378661902730121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21506279694734134720941234871660433440138409903172559311772967471627849175702660478881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G000082TAtanP3 * (q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (21506279694734134720941234871660433440138409903172559311772967471627849175702660478881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G000082TAtanP4 = N3.frac (21506279694734134720941234871660433440138409903172559311772967471627849175702660478881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57ea4a00a0fc359c
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21506279694734134720941234871660433440138409903172559311772967471627849175702660478881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21506279694734134720941234871660433440138409903172559311772967471627849175702660478881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082TAtanP3 * (q11EdgeS005G000082TAtanDown ^ 2)) = q11EdgeS005G000082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082TAtanDown ^ 2) 3 q11EdgeS005G000082TAtanP3 q11EdgeS005G000082TAtanP4 q11EdgeS005G000082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea3d1cb5d3ac9039 : q11EdgeS005G000082TAtanP5 = N3.frac (46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanP5_exact : (q11EdgeS005G000082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G000082TAtanP5 := by
  have hBridge1 : q11EdgeS005G000082TAtanP4 = N3.frac (21506279694734134720941234871660433440138409903172559311772967471627849175702660478881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57ea4a00a0fc359c
  have hBridge2 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge9 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (21506279694734134720941234871660433440138409903172559311772967471627849175702660478881 : Int) * (2153482378661902730121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G000082TAtanP4 * (q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G000082TAtanP5 = N3.frac (46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea3d1cb5d3ac9039
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082TAtanP4 * (q11EdgeS005G000082TAtanDown ^ 2)) = q11EdgeS005G000082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082TAtanDown ^ 2) 4 q11EdgeS005G000082TAtanP4 q11EdgeS005G000082TAtanP5 q11EdgeS005G000082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_a5a08e39cea75e61 : q11EdgeS005G000082TAtanP6 = N3.frac (99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanP6_exact : (q11EdgeS005G000082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G000082TAtanP6 := by
  have hBridge1 : q11EdgeS005G000082TAtanP5 = N3.frac (46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ea3d1cb5d3ac9039
  have hBridge2 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-46405628739 : Int) * (-46405628739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2153482378661902730121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G000082TAtanDown ^ 2) = (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanDown) := pow_two q11EdgeS005G000082TAtanDown
  have hBridge9 : (q11EdgeS005G000082TAtanDown ^ 2) = N3.frac (2153482378661902730121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (46313394353184243761315247108721456845537113553904610310088593654751116160313705086480085048512463163074601 : Int) * (2153482378661902730121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G000082TAtanP5 * (q11EdgeS005G000082TAtanDown ^ 2)) = N3.frac (99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G000082TAtanP6 = N3.frac (99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a5a08e39cea75e61
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G000082TAtanP5 * (q11EdgeS005G000082TAtanDown ^ 2)) = q11EdgeS005G000082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G000082TAtanDown ^ 2) 5 q11EdgeS005G000082TAtanP5 q11EdgeS005G000082TAtanP6 q11EdgeS005G000082TAtanP5_exact hBridge19
def q11EdgeS005G000082TAtanSeries : QI := ⟨((-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419 : Rat) / (5005 * 2 ^ 520)), ((-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G000082TAtanShifted : QI := ⟨((985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Rat) / (477313995361328125 * 2 ^ 520)), ((985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G000082TAtanPositive : QI := ⟨((985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Rat) / (477313995361328125 * 2 ^ 520)), ((985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G000082TAtanValue : QI := ⟨((165289711965 : Rat) / 274877906944), ((330579423931 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_6c82687e70aa46d8 : q11EdgeS005G000082TAtanSeries.lo = N3.frac (-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_4278454b4f77b5f6 : q11EdgeS005G000082TAtanSeries.hi = N3.frac (-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G000082TAtanSeries_exact : atser q11EdgeS005G000082TAtanRatio = q11EdgeS005G000082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G000082TAtanRatio q11EdgeS005G000082TAtanDown q11EdgeS005G000082TAtanUp q11EdgeS005G000082TAtanH0 q11EdgeS005G000082TAtanP6 q11EdgeS005G000082TAtanSeries
    q11EdgeS005G000082TAtanDown_exact q11EdgeS005G000082TAtanUp_exact q11EdgeS005G000082TAtanH0_exact q11EdgeS005G000082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G000082TAtanSeries.lo = N3.frac (-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c82687e70aa46d8
      have hBridge3 : q11EdgeS005G000082TAtanSeries.hi = N3.frac (-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4278454b4f77b5f6
      have hBridge4 : q11EdgeS005G000082TAtanDown = N3.frac (-46405628739) (1099511627776) := by simp only [q11EdgeS005G000082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G000082TAtanUp = N3.frac (-23202814369) (549755813888) := by simp only [q11EdgeS005G000082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G000082TAtanH0 = N3.frac (993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_83eb83008723920c
      have hBridge7 : q11EdgeS005G000082TAtanP6 = N3.frac (99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a5a08e39cea75e61
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-46405628739 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G000082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G000082TAtanDown) = N3.frac (46405628739) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-46405628739) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt16 : (-46405628739 : Int) * (993576524172115256770526560606547048317813373806108740533327613831919365271321424168005216970985417191466899576242087133797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-46107543304517239942010711689046004976972741905135309583452482103740811212565472013877192060970691405170241020542486720317472201391983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanH0) = N3.frac (-46107543304517239942010711689046004976972741905135309583452482103740811212565472013877192060970691405170241020542486720317472201391983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (46405628739 : Int) * (99735078635601939290791978606682431374358125979112031451692356518165389156527747944907473308466877234761965650414699638292756721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4628269031418714262516909520500935414832308718614463800435326709826009758597283029483146432059265930235054723011015212802811256187573004819 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G000082TAtanDown) * q11EdgeS005G000082TAtanP6) = N3.frac (4628269031418714262516909520500935414832308718614463800435326709826009758597283029483146432059265930235054723011015212802811256187573004819) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (4628269031418714262516909520500935414832308718614463800435326709826009758597283029483146432059265930235054723011015212802811256187573004819 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4628269031418714262516909520500935414832308718614463800435326709826009758597283029483146432059265930235054723011015212802811256187573004819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G000082TAtanDown) * q11EdgeS005G000082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (4628269031418714262516909520500935414832308718614463800435326709826009758597283029483146432059265930235054723011015212802811256187573004819) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt34 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt36 : ((-46107543304517239942010711689046004976972741905135309583452482103740811212565472013877192060970691405170241020542486720317472201391983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4628269031418714262516909520500935414832308718614463800435326709826009758597283029483146432059265930235054723011015212802811256187573004819 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanH0) - (((-q11EdgeS005G000082TAtanDown) * q11EdgeS005G000082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt39 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt41 : ((-46107543304517239942010711689046004976972741905135309583452482103740811212565472013877192060970691405170241020542486720317472201391983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4628269031418714262516909520500935414832308718614463800435326709826009758597283029483146432059265930235054723011015212802811256187573004819 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-724627794537796654029610108678753637324470874456942243909214734182914279710765251609345304638029985358572329446027403474505238895352115687449223708213343975789 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanH0) + (((-q11EdgeS005G000082TAtanDown) * q11EdgeS005G000082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-724627794537796654029610108678753637324470874456942243909214734182914279710765251609345304638029985358572329446027403474505238895352115687449223708213343975789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-23202814369 : Int) * 1099511627776 - (-46405628739 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G000082TAtanUp - q11EdgeS005G000082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt51 : ((-724627794537796654029610108678753637324470874456942243909214734182914279710765251609345304638029985358572329446027403474505238895352115687449223708213343975789 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanH0) + (((-q11EdgeS005G000082TAtanDown) * q11EdgeS005G000082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G000082TAtanUp - q11EdgeS005G000082TAtanDown)) = N3.frac (-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt55 : (-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanH0) - (((-q11EdgeS005G000082TAtanDown) * q11EdgeS005G000082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G000082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt59 : (-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G000082TAtanDown * q11EdgeS005G000082TAtanH0) + (((-q11EdgeS005G000082TAtanDown) * q11EdgeS005G000082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G000082TAtanUp - q11EdgeS005G000082TAtanDown)) = q11EdgeS005G000082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_f28a6f371a4beea5 : q11EdgeS005G000082TAtanShifted.lo = N3.frac (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_17e7a5d4a218beb9 : q11EdgeS005G000082TAtanShifted.hi = N3.frac (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G000082TAtanShifted_exact : atanS q11EdgeS005G000082TAtanReduced = q11EdgeS005G000082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G000082TAtanReduced q11EdgeS005G000082TAtanRatio q11EdgeS005G000082TAtanIndex q11EdgeS005G000082TAtanSeries q11EdgeS005G000082TAtanShifted
    q11EdgeS005G000082TAtanIndex_exact q11EdgeS005G000082TAtanRatio_exact q11EdgeS005G000082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G000082TAtanShifted.lo = N3.frac (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f28a6f371a4beea5
      have hBridge3 : q11EdgeS005G000082TAtanShifted.hi = N3.frac (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17e7a5d4a218beb9
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (643501108793284386802 : Rat) = N3.frac (643501108793284386802) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (643501108793284386802 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (643501108793284386802 : Int) * 1 * (500000000000000000000 : Int) = (321750554396642193401 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((643501108793284386802 : Rat) / ((10 : Rat)^21)) = N3.frac (321750554396642193401) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (643501108793284386803 : Rat) = N3.frac (643501108793284386803) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (643501108793284386803 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (643501108793284386803 : Int) * 1 * (1000000000000000000000 : Int) = (643501108793284386803 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((643501108793284386803 : Rat) / ((10 : Rat)^21)) = N3.frac (643501108793284386803) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G000082TAtanSeries.lo = N3.frac (-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c82687e70aa46d8
      have hBridge23 : q11EdgeS005G000082TAtanSeries.hi = N3.frac (-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4278454b4f77b5f6
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((321750554396642193401 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-724627794537796657593377262871163619462491205242662513330092447516051406045966818175372818757937918060595082131662169755497375613833829545613890972644557686419 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Int) * 500000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G000082TAtanSeries.lo) = N3.frac (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt32 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-724627794522172302535278567560688743189356077096670510205176553572864199127840266056552377709327853312739552130372469684242598747760398569174385840255361644909 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G000082TAtanSeries.hi) = N3.frac (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G000082TAtanSeries.lo) = q11EdgeS005G000082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt39 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt40 : (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G000082TAtanSeries.hi) = q11EdgeS005G000082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G000082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_b98c824cc8d4e025 : q11EdgeS005G000082TAtanPositive.lo = N3.frac (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3e1cc97fad49348 : q11EdgeS005G000082TAtanPositive.hi = N3.frac (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G000082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G000082TAtanPositive_exact : atanP q11EdgeS005G000082TAtanMagnitude = q11EdgeS005G000082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G000082TAtanMagnitude q11EdgeS005G000082TAtanReduced q11EdgeS005G000082TAtanShifted q11EdgeS005G000082TAtanPositive q11EdgeS005G000082TAtanReduced_exact q11EdgeS005G000082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G000082TAtanMagnitude = N3.frac (171519267) (250000000) := by simp only [q11EdgeS005G000082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082TAtanShifted.lo = N3.frac (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f28a6f371a4beea5
  have hBridge3 : q11EdgeS005G000082TAtanShifted.hi = N3.frac (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17e7a5d4a218beb9
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (171519267 : Int) * 1 ≤ (1 : Int) * 250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G000082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G000082TAtanPositive.lo = N3.frac (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b98c824cc8d4e025
  have hBridge10 : q11EdgeS005G000082TAtanPositive.hi = N3.frac (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3e1cc97fad49348
  have hInt11 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS005G000082TAtanShifted.lo = q11EdgeS005G000082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt17 : (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS005G000082TAtanShifted.hi = q11EdgeS005G000082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS005G000082TAtanValue_exact : atanI q11LiteralS005G000082T = q11EdgeS005G000082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G000082T q11EdgeS005G000082TAtanMagnitude q11EdgeS005G000082TAtanPositive q11EdgeS005G000082TAtanValue q11EdgeS005G000082TAtanMagnitude_exact q11EdgeS005G000082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G000082T = N3.frac (171519267) (250000000) := by simp only [q11LiteralS005G000082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G000082TAtanPositive.lo = N3.frac (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b98c824cc8d4e025
  have hBridge3 : q11EdgeS005G000082TAtanPositive.hi = N3.frac (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3e1cc97fad49348
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 250000000 ≤ (171519267 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G000082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt10 : (661158847860 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1479563960129648550814459914569493404102424049427719158134949965572827873569679438025048175480145652040506792067937757649221455717830787554351608742248711750197710005706162176 rfl
  have hInt11 : (985162566429712416454368715877874469929855092645243758872820722141588705865169421127141245550989018350173672015230100792610363970372591318606437358089271862425536157161511901 : Int) * 1099511627776 < ((661158847860 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158768039122370455127141528692719971582005294616834769001437364159287091530860176694028505728969378613511993337906057890891781183384851668839319316233976249802289994293837823 rfl
  have hBridge12 : (rdn q11EdgeS005G000082TAtanPositive.lo) = N3.frac (661158847860) 1099511627776 := root129_rdn_cert (661158847860 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((661158847862 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1479564335619084381595604689282513659976632908545772797903796923872402191197345869905569962851510534765720760056527165438751381179050791429793961121484009228616121613302104063 rfl
  have hInt15 : (985162566431202471068939128652432701959281413188122214001598479383962728225507269497257695180301791007405216080900590112896681880121680733553699445659317995719733860122338339 : Int) * 1099511627776 ≤ (661158847862 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 158767663632934624345996753979699715707796435498781129232590405859712773903193744813506718357604495888298025349316650101361855722164847793396966936998678771383878386697895936 rfl
  have hBridge16 : (rup q11EdgeS005G000082TAtanPositive.hi) = N3.frac (661158847862) 1099511627776 := root129_rup_cert (661158847862 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G000082TAtanValue.lo = N3.frac (165289711965) (274877906944) := by simp only [q11EdgeS005G000082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G000082TAtanValue.hi = N3.frac (330579423931) (549755813888) := by simp only [q11EdgeS005G000082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (661158847860 : Int) * 274877906944 = (165289711965 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G000082TAtanPositive.lo) = q11EdgeS005G000082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (661158847862 : Int) * 549755813888 = (330579423931 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G000082TAtanPositive.hi) = q11EdgeS005G000082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G000082T : QI := ⟨((165289711965 : Rat) / 137438953472), ((330579423931 : Rat) / 274877906944)⟩
theorem q11EdgeS005G000082T_exact : smul 2 (atanI q11LiteralS005G000082T) = q11EdgeS005G000082T := by
  exact q11TFromAtan082_exact q11LiteralS005G000082T q11EdgeS005G000082TAtanValue q11EdgeS005G000082T q11EdgeS005G000082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G000082TAtanValue.lo = N3.frac (165289711965) (274877906944) := by simp only [q11EdgeS005G000082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G000082TAtanValue.hi = N3.frac (330579423931) (549755813888) := by simp only [q11EdgeS005G000082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G000082T.lo = N3.frac (165289711965) (137438953472) := by simp only [q11EdgeS005G000082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G000082T.hi = N3.frac (330579423931) (274877906944) := by simp only [q11EdgeS005G000082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (165289711965 : Int) * (137438953472 : Int) = (165289711965 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G000082TAtanValue.lo) = N3.frac (165289711965) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (165289711965 : Int) * 137438953472 = (165289711965 : Int) * 137438953472 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G000082TAtanValue.lo) = q11EdgeS005G000082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (330579423931 : Int) * (274877906944 : Int) = (330579423931 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G000082TAtanValue.hi) = N3.frac (330579423931) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (330579423931 : Int) * 274877906944 = (330579423931 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G000082TAtanValue.hi) = q11EdgeS005G000082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
