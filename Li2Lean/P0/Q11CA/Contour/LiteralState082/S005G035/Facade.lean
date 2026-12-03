/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.Edges08_08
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

def q11EdgeS005G035082PE : List EV := [q11EdgeS005G035082P00, q11EdgeS005G035082P01, q11EdgeS005G035082P02, q11EdgeS005G035082P03, q11EdgeS005G035082P04, q11EdgeS005G035082P05, q11EdgeS005G035082P06, q11EdgeS005G035082P07, q11EdgeS005G035082P08]
def q11EdgeS005G035082FE : List EV := [q11EdgeS005G035082F00, q11EdgeS005G035082F01, q11EdgeS005G035082F02, q11EdgeS005G035082F03, q11EdgeS005G035082F04]
theorem q11EdgeS005G035082PE_exact : q11PEdges q11EdgeS005G035082X q11EdgeS005G035082Y = q11EdgeS005G035082PE := by
  change [edge (q11EdgeS005G035082X - pinnedEdge 0) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X - pinnedEdge 1) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X - pinnedEdge 2) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X - pinnedEdge 3) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X - pinnedEdge 4) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X - pinnedEdge 5) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X - pinnedEdge 6) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X - pinnedEdge 7) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X - pinnedEdge 8) q11EdgeS005G035082Y] = q11EdgeS005G035082PE
  rw [q11EdgeS005G035082P00_exact, q11EdgeS005G035082P01_exact, q11EdgeS005G035082P02_exact, q11EdgeS005G035082P03_exact, q11EdgeS005G035082P04_exact, q11EdgeS005G035082P05_exact, q11EdgeS005G035082P06_exact, q11EdgeS005G035082P07_exact, q11EdgeS005G035082P08_exact]
  rfl
theorem q11EdgeS005G035082FE_exact : q11FEdges q11EdgeS005G035082X q11EdgeS005G035082Y = q11EdgeS005G035082FE := by
  change [edge (q11EdgeS005G035082X + frequencyEdge 0) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X + frequencyEdge 1) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X + frequencyEdge 2) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X + frequencyEdge 3) q11EdgeS005G035082Y, edge (q11EdgeS005G035082X + frequencyEdge 4) q11EdgeS005G035082Y] = q11EdgeS005G035082FE
  rw [q11EdgeS005G035082F00_exact, q11EdgeS005G035082F01_exact, q11EdgeS005G035082F02_exact, q11EdgeS005G035082F03_exact, q11EdgeS005G035082F04_exact]
  rfl
def q11EdgeS005G035082W : QI := ⟨((-53366973492609330538055434012064733581221445155291 : Rat) / 51786070214308729202933760000000000000000000000000), ((-13341743366694180565798980878486407819182567472541 : Rat) / 12946517553577182300733440000000000000000000000000)⟩
def q11EdgeS005G035082D : QI := ⟨((1623190968613061538669352898197288623898797789 : Rat) / 707052478659361849384055603200000000000000000), ((1623190969966928714370748818580651603695854781 : Rat) / 707052478659361849384055603200000000000000000)⟩
theorem q11EdgeS005G035082WCore_exact : q11WIcore q11EdgeS005G035082X q11EdgeS005G035082PE q11EdgeS005G035082FE q11EdgeS005G035082E0 q11EdgeS005G035082E2 q11LiteralS005G035082FS48 = q11EdgeS005G035082W := by
  exact q11WICore082_exact q11EdgeS005G035082X q11EdgeS005G035082PE q11EdgeS005G035082FE q11EdgeS005G035082E0 q11EdgeS005G035082E2 q11LiteralS005G035082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G035082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G035082X = (Li2Lean.P0.Q11Data.N3.frac (-30645698831623649231) (257224193286442405000)) := by unfold q11EdgeS005G035082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G035082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (464668238635) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (464668238637) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G035082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8754955287) (17179869184)), (Li2Lean.P0.Q11Data.N3.frac (280158569185) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G035082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (628285324167) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (314142662085) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G035082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (168089726631) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (672358906527) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G035082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (347825015185) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (695650030373) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G035082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (700654548801) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (700654548803) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G035082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (689381828263) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (689381828279) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G035082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (663469160601) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (663469160605) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G035082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (312134616599) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (624269233201) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G035082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-237462216291) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-118731108145) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G035082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-309977309819) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-619954619635) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G035082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (71819378739) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (71819379111) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G035082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1233910716941) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (616955358709) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G035082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2724184821225) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2724184821231) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G035082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (176520710691) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (176520710693) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G035082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (163158477137) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (40789619285) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G035082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-174234308391) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-348468616693) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G035082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0035 : ((464668238635 : Int) * (1099511627776) - (624269233201) * (1099511627776)) * (549755813888) = (-79800497283) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (464668238635) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (624269233201) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-79800497283) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((464668238637 : Int) * (549755813888) - (312134616599) * (1099511627776)) * (1099511627776) = (-159600994561) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (464668238637) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (312134616599) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-159600994561) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-79800497283) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-159600994561) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((176520710691 : Int) * (274877906944) - (40789619285) * (1099511627776)) * (1099511627776) = (13362233551) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (176520710691) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (40789619285) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (13362233551) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((176520710693 : Int) * (1099511627776) - (163158477137) * (1099511627776)) * (274877906944) = (3340558389) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (176520710693) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (163158477137) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3340558389) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082E0.g q11EdgeS005G035082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13362233551) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3340558389) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-79800497283 : Int) * (1099511627776) + (13362233551) * (549755813888)) * (1099511627776) = (-146238761015) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-79800497283) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (13362233551) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-146238761015) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-159600994561 : Int) * (274877906944) + (3340558389) * (1099511627776)) * (1099511627776) = (-146238761005) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-159600994561) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (3340558389) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-146238761005) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082E0.g q11EdgeS005G035082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-146238761015) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-146238761005) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (16857444731220289454080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((-30645698831623649231 : Int) * (157148464642155793327314923)) * (16857444731220289454080000000000000000000000000) = (-4815924519275564148017683686840729896023774213) * (257224193286442405000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (-30645698831623649231) (257224193286442405000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4815924519275564148017683686840729896023774213) (16857444731220289454080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (134859557849762315632640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((-30645698831623649231 : Int) * (1257187716482548928405104471)) * (134859557849762315632640000000000000000000000000) = (-38527396134140853279731600445477290860813811801) * (257224193286442405000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (-30645698831623649231) (257224193286442405000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-38527396134140853279731600445477290860813811801) (134859557849762315632640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (257224193286442405000) := by decide +kernel
      have hN3W0077 : (-30645698831623649231 : Int) * 1 < (0 : Int) * (257224193286442405000) := by decide +kernel
      have hN3W0078 : (Li2Lean.P0.Q11Data.N3.frac (-30645698831623649231) (257224193286442405000)) < (0 : Rat) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.lt hN3W0076 hN3W0075 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4815924519275564148017683686840729896023774213) (16857444731220289454080000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-38527396134140853279731600445477290860813811801) (134859557849762315632640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_neg (not_le_of_gt hN3W0078)]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-237462216291 : Int) * (1099511627776) - (176520710693) * (549755813888)) * (1099511627776) = (-651445143275) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-237462216291) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (176520710693) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-651445143275) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-118731108145 : Int) * (1099511627776) - (176520710691) * (274877906944)) * (1099511627776) = (-651445143271) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-118731108145) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (176520710691) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-651445143271) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-651445143275) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-651445143271) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (16857444731220289454080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (4214361182805072363520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((-4815924519275564148017683686840729896023774213 : Int) * (1099511627776) + (-651445143275) * (16857444731220289454080000000000000000000000000)) * (4214361182805072363520000000000000000000000000) = (-3700930734706894589564341715109397218573814647) * (16857444731220289454080000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (-4815924519275564148017683686840729896023774213) (16857444731220289454080000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-651445143275) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-3700930734706894589564341715109397218573814647) (4214361182805072363520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (134859557849762315632640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (134859557849762315632640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((-38527396134140853279731600445477290860813811801 : Int) * (1099511627776) + (-651445143271) * (134859557849762315632640000000000000000000000000)) * (134859557849762315632640000000000000000000000000) = (-118429783490066350748257871671883388272923186801) * (134859557849762315632640000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (-38527396134140853279731600445477290860813811801) (134859557849762315632640000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-651445143271) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-118429783490066350748257871671883388272923186801) (134859557849762315632640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3700930734706894589564341715109397218573814647) (4214361182805072363520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-118429783490066350748257871671883388272923186801) (134859557849762315632640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (4214361182805072363520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (4214361182805072363520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((-3700930734706894589564341715109397218573814647 : Int) * (2000000000000000000000) + (1693147180559945309417) * (4214361182805072363520000000000000000000000000)) * (4214361182805072363520000000000000000000000000) = (-133163857443052320319040106015256266939894647) * (4214361182805072363520000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (-3700930734706894589564341715109397218573814647) (4214361182805072363520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-133163857443052320319040106015256266939894647) (4214361182805072363520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (134859557849762315632640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (134859557849762315632640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((-118429783490066350748257871671883388272923186801 : Int) * (1000000000000000000000) + (846573590279972654709) * (134859557849762315632640000000000000000000000000)) * (134859557849762315632640000000000000000000000000) = (-4261243417623398132340790401945996662821426801) * (134859557849762315632640000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (-118429783490066350748257871671883388272923186801) (134859557849762315632640000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4261243417623398132340790401945996662821426801) (134859557849762315632640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-133163857443052320319040106015256266939894647) (4214361182805072363520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4261243417623398132340790401945996662821426801) (134859557849762315632640000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((464668238635 : Int) * (549755813888) - (280158569185) * (1099511627776)) * (1099511627776) = (-95648899735) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (464668238635) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (280158569185) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-95648899735) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((464668238637 : Int) * (17179869184) - (8754955287) * (1099511627776)) * (1099511627776) = (-95648899731) * (1099511627776) * (17179869184) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (464668238637) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (8754955287) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (-95648899731) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-95648899735) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-95648899731) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-95648899735)) * (20615843020800000000000) = (-133908459629) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-95648899735) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-95648899731)) * (34359738368000000000000) = (-223180766039) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-95648899731) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((8754955287 : Int) * (549755813888) - (314142662085) * (17179869184)) * (549755813888) = (-33984092901) * (17179869184) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (8754955287) (17179869184)) - (Li2Lean.P0.Q11Data.N3.frac (314142662085) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-33984092901) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((280158569185 : Int) * (1099511627776) - (628285324167) * (549755813888)) * (1099511627776) = (-67968185797) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (280158569185) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (628285324167) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-67968185797) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-33984092901) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-67968185797) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-33984092901)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-33984092901) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-67968185797)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-67968185797) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0270 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0271 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((628285324167 : Int) * (1099511627776) - (672358906527) * (1099511627776)) * (137438953472) = (-5509197795) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (628285324167) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (672358906527) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5509197795) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((314142662085 : Int) * (274877906944) - (168089726631) * (549755813888)) * (549755813888) = (-22036791177) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (314142662085) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (168089726631) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-22036791177) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5509197795) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (-22036791177) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (137438953472000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-5509197795)) * (137438953472000000000) = (-1582280631310220809) * (15000000000) * (137438953472) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5509197795) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (-1582280631310220809) (137438953472000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-22036791177)) * (2748779069440000000000) = (-31645612621896309927) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-22036791177) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-31645612621896309927) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1582280631310220809) (137438953472000000000)), (Li2Lean.P0.Q11Data.N3.frac (-31645612621896309927) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((168089726631 : Int) * (1099511627776) - (695650030373) * (274877906944)) * (1099511627776) = (-23291123849) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (168089726631) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (695650030373) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-23291123849) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((672358906527 : Int) * (549755813888) - (347825015185) * (1099511627776)) * (1099511627776) = (-23291123843) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (672358906527) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (347825015185) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-23291123843) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-23291123849) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-23291123843) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-23291123849)) * (412316860416000000000000) = (-4819845011519811282121) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-23291123849) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4819845011519811282121) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-23291123843)) * (412316860416000000000000) = (-4819845010278176474947) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-23291123843) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-4819845010278176474947) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4819845011519811282121) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4819845010278176474947) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((347825015185 : Int) * (1099511627776) - (700654548803) * (549755813888)) * (1099511627776) = (-5004518433) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (347825015185) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (700654548803) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5004518433) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((695650030373 : Int) * (1099511627776) - (700654548801) * (1099511627776)) * (274877906944) = (-1251129607) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (695650030373) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (700654548801) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1251129607) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5004518433) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1251129607) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (-5004518433)) * (2748779069440000000000) = (-8702997409590955807) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-5004518433) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-8702997409590955807) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (-1251129607)) * (2061584302080000000000) = (-6527248050671862059) * (7500000000) * (274877906944) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-1251129607) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-6527248050671862059) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8702997409590955807) (2748779069440000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6527248050671862059) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((700654548801 : Int) * (1099511627776) - (689381828279) * (1099511627776)) * (549755813888) = (5636360261) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (700654548801) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (689381828279) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5636360261) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((700654548803 : Int) * (1099511627776) - (689381828263) * (1099511627776)) * (274877906944) = (2818180135) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (700654548803) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (689381828263) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2818180135) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5636360261) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2818180135) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (5636360261)) * (51539607552000000000000) = (453246228109504259591) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5636360261) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (453246228109504259591) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2818180135)) * (5153960755200000000000) = (45324622883323657337) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2818180135) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (45324622883323657337) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (453246228109504259591) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (45324622883323657337) (5153960755200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((689381828263 : Int) * (1099511627776) - (663469160605) * (1099511627776)) * (549755813888) = (12956333829) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (689381828263) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (663469160605) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12956333829) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((689381828279 : Int) * (1099511627776) - (663469160601) * (1099511627776)) * (549755813888) = (12956333839) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (689381828279) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (663469160601) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12956333839) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12956333829) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (12956333839) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (12956333829)) * (17179869184000000000000) = (404885432151931222057) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12956333829) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (404885432151931222057) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (12956333839)) * (51539607552000000000000) = (1214656297393293666161) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12956333839) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1214656297393293666161) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (404885432151931222057) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1214656297393293666161) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0533 : ((663469160601 : Int) * (1099511627776) - (624269233201) * (1099511627776)) * (137438953472) = (4899990925) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (663469160601) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (624269233201) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4899990925) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((663469160605 : Int) * (549755813888) - (312134616599) * (1099511627776)) * (1099511627776) = (39199927407) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (663469160605) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (312134616599) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (39199927407) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4899990925) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (39199927407) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (4899990925)) * (515396075520000000000) = (18374965968554000363) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4899990925) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (18374965968554000363) (515396075520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (39199927407)) * (34359738368000000000000) = (1224997731455683357531) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (39199927407) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1224997731455683357531) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18374965968554000363) (515396075520000000000)), (Li2Lean.P0.Q11Data.N3.frac (1224997731455683357531) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((-309977309819 : Int) * (274877906944) - (-118731108145) * (549755813888)) * (549755813888) = (-72515093529) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (-309977309819) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-118731108145) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-72515093529) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((-619954619635 : Int) * (549755813888) - (-237462216291) * (1099511627776)) * (1099511627776) = (-145030187053) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (-619954619635) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-237462216291) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-145030187053) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-72515093529) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-145030187053) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (-72515093529)) * (34359738368000000000000) = (-3526871663731798013813) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-72515093529) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-3526871663731798013813) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (-145030187053)) * (206158430208000000000000) = (-21161229981661242378923) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (-145030187053) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-21161229981661242378923) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3526871663731798013813) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-21161229981661242378923) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0618 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((71819378739 : Int) * (1099511627776) - (-619954619635) * (1099511627776)) * (549755813888) = (345886999187) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (71819378739) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-619954619635) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (345886999187) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((71819379111 : Int) * (549755813888) - (-309977309819) * (1099511627776)) * (1099511627776) = (691773998749) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (71819379111) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-309977309819) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (691773998749) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (345886999187) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (691773998749) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (345886999187)) * (164926744166400000000000) = (22554553640975350656647) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (345886999187) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (22554553640975350656647) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (691773998749)) * (329853488332800000000000) = (45109107306403651656169) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (691773998749) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (45109107306403651656169) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22554553640975350656647) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (45109107306403651656169) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((1233910716941 : Int) * (1099511627776) - (71819379111) * (1099511627776)) * (549755813888) = (581045668915) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1233910716941) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (71819379111) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (581045668915) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((616955358709 : Int) * (1099511627776) - (71819378739) * (549755813888)) * (1099511627776) = (1162091338679) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (616955358709) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (71819378739) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1162091338679) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F03.g q11EdgeS005G035082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (581045668915) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1162091338679) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (581045668915)) * (54975581388800000000000) = (259050912875300172187) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (581045668915) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (259050912875300172187) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1162091338679)) * (549755813888000000000000) = (2590509130645574343931) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1162091338679) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2590509130645574343931) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F03.g q11EdgeS005G035082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (259050912875300172187) (54975581388800000000000)), (Li2Lean.P0.Q11Data.N3.frac (2590509130645574343931) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0707 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((2724184821225 : Int) * (549755813888) - (616955358709) * (1099511627776)) * (1099511627776) = (1490274103807) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (2724184821225) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (616955358709) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1490274103807) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((2724184821231 : Int) * (1099511627776) - (1233910716941) * (1099511627776)) * (549755813888) = (745137052145) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (2724184821231) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1233910716941) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (745137052145) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F04.g q11EdgeS005G035082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1490274103807) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (745137052145) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1490274103807)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1490274103807) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (745137052145)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (745137052145) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F04.g q11EdgeS005G035082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (134859557849762315632640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (134859557849762315632640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((-146238761015 : Int) * (134859557849762315632640000000000000000000000000) - (-4261243417623398132340790401945996662821426801) * (1099511627776)) * (134859557849762315632640000000000000000000000000) = (-13675533377426373321686786557187151530537948199) * (1099511627776) * (134859557849762315632640000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (-146238761015) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-4261243417623398132340790401945996662821426801) (134859557849762315632640000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-13675533377426373321686786557187151530537948199) (134859557849762315632640000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (4214361182805072363520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (16857444731220289454080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((-146238761005 : Int) * (4214361182805072363520000000000000000000000000) - (-133163857443052320319040106015256266939894647) * (1099511627776)) * (16857444731220289454080000000000000000000000000) = (-1709441669455694583792538520090376452015812037) * (1099511627776) * (4214361182805072363520000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (-146238761005) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-133163857443052320319040106015256266939894647) (4214361182805072363520000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1709441669455694583792538520090376452015812037) (16857444731220289454080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082E0.g q11EdgeS005G035082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13675533377426373321686786557187151530537948199) (134859557849762315632640000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1709441669455694583792538520090376452015812037) (16857444731220289454080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (20615843020800000000000) + (-133908459629) * (1)) * (20615843020800000000000) = (-133908459629) * (1) * (20615843020800000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (34359738368000000000000) + (-223180766039) * (1)) * (34359738368000000000000) = (-223180766039) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-133908459629 : Int) * (1) + (0) * (20615843020800000000000)) * (20615843020800000000000) = (-133908459629) * (20615843020800000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-223180766039 : Int) * (1) + (0) * (34359738368000000000000)) * (34359738368000000000000) = (-223180766039) * (34359738368000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (137438953472000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-133908459629 : Int) * (137438953472000000000) + (-1582280631310220809) * (20615843020800000000000)) * (20615843020800000000000) = (-237342094830441580979) * (20615843020800000000000) * (137438953472000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-133908459629) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1582280631310220809) (137438953472000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-237342094830441580979) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-223180766039 : Int) * (2748779069440000000000) + (-31645612621896309927) * (34359738368000000000000)) * (68719476736000000000000) = (-791140315993769280253) * (34359738368000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-223180766039) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-31645612621896309927) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-791140315993769280253) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-237342094830441580979) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (-791140315993769280253) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-237342094830441580979 : Int) * (412316860416000000000000) + (-4819845011519811282121) * (20615843020800000000000)) * (412316860416000000000000) = (-9566686908128642901701) * (20615843020800000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-237342094830441580979) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-4819845011519811282121) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-9566686908128642901701) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-791140315993769280253 : Int) * (412316860416000000000000) + (-4819845010278176474947) * (68719476736000000000000)) * (82463372083200000000000) = (-1913337381248158431293) * (68719476736000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-791140315993769280253) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-4819845010278176474947) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1913337381248158431293) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9566686908128642901701) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1913337381248158431293) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-9566686908128642901701 : Int) * (2748779069440000000000) + (-8702997409590955807) * (412316860416000000000000)) * (412316860416000000000000) = (-10872136519567286272751) * (412316860416000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-9566686908128642901701) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-8702997409590955807) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10872136519567286272751) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-1913337381248158431293 : Int) * (2061584302080000000000) + (-6527248050671862059) * (82463372083200000000000)) * (82463372083200000000000) = (-2174427303275032913653) * (82463372083200000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-1913337381248158431293) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-6527248050671862059) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2174427303275032913653) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-10872136519567286272751) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2174427303275032913653) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-10872136519567286272751 : Int) * (51539607552000000000000) + (453246228109504259591) * (412316860416000000000000)) * (412316860416000000000000) = (-7246166694691252196023) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-10872136519567286272751) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (453246228109504259591) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-7246166694691252196023) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-2174427303275032913653 : Int) * (5153960755200000000000) + (45324622883323657337) * (82463372083200000000000)) * (82463372083200000000000) = (-1449233337141854396261) * (82463372083200000000000) * (5153960755200000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-2174427303275032913653) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (45324622883323657337) (5153960755200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1449233337141854396261) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7246166694691252196023) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1449233337141854396261) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-7246166694691252196023 : Int) * (17179869184000000000000) + (404885432151931222057) * (412316860416000000000000)) * (82463372083200000000000) = (494216735391019426669) * (412316860416000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-7246166694691252196023) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (404885432151931222057) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (494216735391019426669) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-1449233337141854396261 : Int) * (51539607552000000000000) + (1214656297393293666161) * (82463372083200000000000)) * (137438953472000000000000) = (823694564479025782661) * (82463372083200000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-1449233337141854396261) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1214656297393293666161) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (823694564479025782661) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (494216735391019426669) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (823694564479025782661) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (515396075520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((494216735391019426669 : Int) * (515396075520000000000) + (18374965968554000363) * (82463372083200000000000)) * (27487790694400000000000) = (1144737096786553161583) * (82463372083200000000000) * (515396075520000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (494216735391019426669) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (18374965968554000363) (515396075520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1144737096786553161583) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((823694564479025782661 : Int) * (34359738368000000000000) + (1224997731455683357531) * (137438953472000000000000)) * (27487790694400000000000) = (1144737098060351842557) * (137438953472000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (823694564479025782661) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1224997731455683357531) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1144737098060351842557) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1144737096786553161583) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (1144737098060351842557) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (1144737096786553161583)) * (13743895347200000000000) = (1144737096786553161583) * (1) * (27487790694400000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1144737096786553161583) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1144737096786553161583) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (1144737098060351842557)) * (13743895347200000000000) = (1144737098060351842557) * (1) * (27487790694400000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1144737098060351842557) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1144737098060351842557) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1144737096786553161583) (13743895347200000000000)), (Li2Lean.P0.Q11Data.N3.frac (1144737098060351842557) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (134859557849762315632640000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (4315505851192394100244480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-13675533377426373321686786557187151530537948199 : Int) * (13743895347200000000000) - (1144737098060351842557) * (134859557849762315632640000000000000000000000000)) * (4315505851192394100244480000000000000000000000000) = (-797058079520072065750661005803143670247966295493) * (134859557849762315632640000000000000000000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-13675533377426373321686786557187151530537948199) (134859557849762315632640000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1144737098060351842557) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-797058079520072065750661005803143670247966295493) (4315505851192394100244480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (16857444731220289454080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (4315505851192394100244480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-1709441669455694583792538520090376452015812037 : Int) * (13743895347200000000000) - (1144737096786553161583) * (16857444731220289454080000000000000000000000000)) * (4315505851192394100244480000000000000000000000000) = (-797058078423120310198990247841364065948225615847) * (16857444731220289454080000000000000000000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-1709441669455694583792538520090376452015812037) (16857444731220289454080000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1144737096786553161583) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-797058078423120310198990247841364065948225615847) (4315505851192394100244480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082E0.g q11EdgeS005G035082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-797058079520072065750661005803143670247966295493) (4315505851192394100244480000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-797058078423120310198990247841364065948225615847) (4315505851192394100244480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (34359738368000000000000) + (-3526871663731798013813) * (1)) * (34359738368000000000000) = (-3526871663731798013813) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-3526871663731798013813) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3526871663731798013813) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (-21161229981661242378923) * (1)) * (206158430208000000000000) = (-21161229981661242378923) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-21161229981661242378923) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-21161229981661242378923) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3526871663731798013813) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-21161229981661242378923) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((-3526871663731798013813 : Int) * (164926744166400000000000) + (22554553640975350656647) * (34359738368000000000000)) * (824633720832000000000000) = (28127848275313600951723) * (34359738368000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (-3526871663731798013813) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (22554553640975350656647) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (28127848275313600951723) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((-21161229981661242378923 : Int) * (329853488332800000000000) + (45109107306403651656169) * (206158430208000000000000)) * (1649267441664000000000000) = (56255696678728319249461) * (206158430208000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (-21161229981661242378923) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (45109107306403651656169) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (56255696678728319249461) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28127848275313600951723) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (56255696678728319249461) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((28127848275313600951723 : Int) * (54975581388800000000000) + (259050912875300172187) * (824633720832000000000000)) * (12884901888000000000000) = (500212687006923492727) * (824633720832000000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (28127848275313600951723) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (259050912875300172187) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (500212687006923492727) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((56255696678728319249461 : Int) * (549755813888000000000000) + (2590509130645574343931) * (1649267441664000000000000)) * (824633720832000000000000) = (32013612035332521140627) * (1649267441664000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (56255696678728319249461) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2590509130645574343931) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (32013612035332521140627) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F03.g q11EdgeS005G035082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (500212687006923492727) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (32013612035332521140627) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((500212687006923492727 : Int) * (1) + (0) * (12884901888000000000000)) * (12884901888000000000000) = (500212687006923492727) * (12884901888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (500212687006923492727) (12884901888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (500212687006923492727) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((32013612035332521140627 : Int) * (1) + (0) * (824633720832000000000000)) * (824633720832000000000000) = (32013612035332521140627) * (824633720832000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (32013612035332521140627) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (32013612035332521140627) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F03.g q11EdgeS005G035082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F04.g q11EdgeS005G035082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (500212687006923492727) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (32013612035332521140627) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (4315505851192394100244480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (51786070214308729202933760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-797058079520072065750661005803143670247966295493 : Int) * (824633720832000000000000) - (32013612035332521140627) * (4315505851192394100244480000000000000000000000000)) * (51786070214308729202933760000000000000000000000000) = (-11575115784800813827384595135859779972647226405291) * (4315505851192394100244480000000000000000000000000) * (824633720832000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-797058079520072065750661005803143670247966295493) (4315505851192394100244480000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (32013612035332521140627) (824633720832000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-11575115784800813827384595135859779972647226405291) (51786070214308729202933760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (4315505851192394100244480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (12946517553577182300733440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-797058078423120310198990247841364065948225615847 : Int) * (12884901888000000000000) - (500212687006923492727) * (4315505851192394100244480000000000000000000000000)) * (12946517553577182300733440000000000000000000000000) = (-2893778941859203141172046373284724574543895597541) * (4315505851192394100244480000000000000000000000000) * (12884901888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-797058078423120310198990247841364065948225615847) (4315505851192394100244480000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (500212687006923492727) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2893778941859203141172046373284724574543895597541) (12946517553577182300733440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082E0.g q11EdgeS005G035082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F03.g q11EdgeS005G035082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F04.g q11EdgeS005G035082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11575115784800813827384595135859779972647226405291) (51786070214308729202933760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2893778941859203141172046373284724574543895597541) (12946517553577182300733440000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-348468616693) * (51539607552000000000000)) * (51539607552000000000000) = (20796479977909833314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-348468616693) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20796479977909833314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (549755813888) - (-174234308391) * (103079215104000000000000)) * (103079215104000000000000) = (41592959964247969454039) * (103079215104000000000000) * (549755813888) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-174234308391) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (41592959964247969454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G035082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20796479977909833314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41592959964247969454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (20796479977909833314171)) * (25769803776000000000000) = (20796479977909833314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20796479977909833314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20796479977909833314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (41592959964247969454039)) * (51539607552000000000000) = (41592959964247969454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41592959964247969454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (41592959964247969454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G035082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20796479977909833314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (41592959964247969454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (51786070214308729202933760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (51786070214308729202933760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-11575115784800813827384595135859779972647226405291 : Int) * (51539607552000000000000) - (41592959964247969454039) * (51786070214308729202933760000000000000000000000000)) * (51786070214308729202933760000000000000000000000000) = (-53366973492609330538055434012064733581221445155291) * (51786070214308729202933760000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-11575115784800813827384595135859779972647226405291) (51786070214308729202933760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (41592959964247969454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-53366973492609330538055434012064733581221445155291) (51786070214308729202933760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (12946517553577182300733440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (12946517553577182300733440000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-2893778941859203141172046373284724574543895597541 : Int) * (25769803776000000000000) - (20796479977909833314171) * (12946517553577182300733440000000000000000000000000)) * (12946517553577182300733440000000000000000000000000) = (-13341743366694180565798980878486407819182567472541) * (12946517553577182300733440000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-2893778941859203141172046373284724574543895597541) (12946517553577182300733440000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20796479977909833314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-13341743366694180565798980878486407819182567472541) (12946517553577182300733440000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082E0.g q11EdgeS005G035082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F03.g q11EdgeS005G035082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F04.g q11EdgeS005G035082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G035082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-53366973492609330538055434012064733581221445155291) (51786070214308729202933760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-13341743366694180565798980878486407819182567472541) (12946517553577182300733440000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G035082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-53366973492609330538055434012064733581221445155291) (51786070214308729202933760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-13341743366694180565798980878486407819182567472541) (12946517553577182300733440000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G035082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082E0.g q11EdgeS005G035082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F03.g q11EdgeS005G035082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F04.g q11EdgeS005G035082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G035082FS48.v))) q11EdgeS005G035082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082E0.g q11EdgeS005G035082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G035082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F00.g q11EdgeS005G035082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P00.g q11EdgeS005G035082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P01.g q11EdgeS005G035082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P02.g q11EdgeS005G035082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P03.g q11EdgeS005G035082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P04.g q11EdgeS005G035082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P05.g q11EdgeS005G035082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P06.g q11EdgeS005G035082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082P07.g q11EdgeS005G035082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F01.g q11EdgeS005G035082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F02.g q11EdgeS005G035082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F03.g q11EdgeS005G035082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G035082F04.g q11EdgeS005G035082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G035082FS48.v))) = q11EdgeS005G035082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G035082DCore_exact : q11DIcore q11EdgeS005G035082Xp q11EdgeS005G035082Yp q11EdgeS005G035082PE q11EdgeS005G035082FE q11EdgeS005G035082E0 q11EdgeS005G035082E2 q11LiteralS005G035082FS48 = q11EdgeS005G035082D := by
  refine q11DICore082_exact q11EdgeS005G035082Xp q11EdgeS005G035082Yp q11EdgeS005G035082PE q11EdgeS005G035082FE q11EdgeS005G035082E0 q11EdgeS005G035082E2 q11LiteralS005G035082FS48 q11EdgeGlobals082L11 q11EdgeS005G035082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G035082Xp = N3.frac (-14408522008485000) (51444838657288481) := by simp only [q11EdgeS005G035082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G035082Yp = N3.frac (-11494618052519062149) (10288967731457696200) := by simp only [q11EdgeS005G035082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G035082FS48.c0 = N3.frac (-5336377160732467791728648701486838572380471015910476879526482896775373725400887026480101857872497625186286594505424590152565784289776283514249396698777686801766774164955224977248008990551876790961257817298642821814882907567779639778565359997877999932629501280452671474931008549488649712281497376662768753040497430957228310776235089965287022317760329797672564458366795042842271513923765433871474048656556443778390164460843976255394838861767969609706397930849870185041973912379471223061180322318069746262317867084827410848875726262590773255597315289828058609482761289206165608587887671936034035228543363002490970699081082083616779032116138317187682095611455310745659821339084418719738345923573953378213278452635266679530665175828279274778071070305149278662612709775664766578997646648676483150471943989759) (13944625546327044976141106228306022937863061612750838017641889629171431002041598631924930827009893548365174370357112412441822252099006690012639982724594328150956553506778140214027579509791608433651299156907329376078429126824754944293353546117832998150604370575253528793609054098946720989727583445275661321950815831091920325493921526028256443046838495497353180224451868425641844608499010399516375569554726140430033617768619589218140154871019253761849689037404663983160694389537653431740063094793170091122799700286236690817554948512056389969219374592481025548078131505018898027944800693938407299707847274094552674179885590661054339484334392444381085285268707404952580206025135418812877491349287959730657185976143228308272341124515514258345991070735514475748257530997913913369625756368491196849528056010241) := by simp only [q11LiteralS005G035082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G035082FS48.c1 = N3.frac (122644470382888639048350765253563645844722805792892315096893557399624441046075886707080850051218313768989211424075957884110996828433968340399847245881720268301754614136375899187452026177601222690591043767136951760319804377730501992240919579557141822913010137092148236255038288597402334155515929788776323461589600487337047921361083207083925479846343272329520599578758808818120562614924688127075203732788583474750859686928897628734614850227975948922894054068053110550460070880328127139761549313187801850786688716627885820783627364020053551656185012474118115146419413893422879998689161028291516045401045295705928634990521154544130068945575350679365745175535476360257718276737254430302479657286657023720612890091696449650578886893024128982409086208365551372021754860431595533893482997888201051374341843735745162187772666079) (717379011367098067275391596642463318925554290831154749636236706079493178455950882808629958146345887308298262701419145398016575304159408082771650750835558872359646731752305076717361140696551337726275767518085847285195045093249390135670128188575418224666039812422440565085041354094607708491249133742548188596611620973862898583102945008161690711315473341744550343212341360203667397007394505921789455024222251166924121014910039653024346192669816444936244059759376736776200422644375869900438120474276537265019447056410599657160981596238422270354070461583341859056587990436860922238255105723682545478009291928818537575250174656277174043360779015246085048589952971202906253415703036197818942107125590031758306049031391147109769422211965291553933886385513126374833899982551190557675681444491402868271736257000056087812227333921) := by simp only [q11LiteralS005G035082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G035082FS48.s0 = N3.frac (12883154133429038626015250839008259193914644596355563925972906907681255393445036199890693040121472077945317538936083964068997958698753880999123035631910502336414239389720808071253694035766781417040615173825152992398189728118307928557188450380712447104211986764264465233048804886274445412528749900481659336608630560701739622744083186665735840853216826851086141929015448132410081023533076085307205405978513647706906271763210116111852045594098354702745448305235489755373450365278742148066198090174798366999500236256014528946658430283221195667068775058416335427415562222921677856965954782947577825334815275361271496390323090509940859716726072871286471383166066126429462485752535182493948225979183429016286973739037023713857202894861568898182207875371540554368699031970207397289728966608792974137922400000000) (13944625546327044976141106228306022937863061612750838017641889629171431002041598631924930827009893548365174370357112412441822252099006690012639982724594328150956553506778140214027579509791608433651299156907329376078429126824754944293353546117832998150604370575253528793609054098946720989727583445275661321950815831091920325493921526028256443046838495497353180224451868425641844608499010399516375569554726140430033617768619589218140154871019253761849689037404663983160694389537653431740063094793170091122799700286236690817554948512056389969219374592481025548078131505018898027944800693938407299707847274094552674179885590661054339484334392444381085285268707404952580206025135418812877491349287959730657185976143228308272341124515514258345991070735514475748257530997913913369625756368491196849528056010241) := by simp only [q11LiteralS005G035082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G035082FS48.s1 = N3.frac (-706817501081103515612745636696685213915852218501185537949360290805760265969743706850659661892833357421061396257384453397779113448999202580333271673480898023273403936767968445957715352493515937779626766916768233615163638769091436359898263776595711393192570651838055624254012522956219395891143330014277145289906632439908149297921799340005353914111107099081615025259465125533522690067057895422319772549352085240487892115121808358158617015557287848326013286296621770365480164260631364132991479186372189592318453668632139519031068256898198900617581778892853670126828310321528405569854287136321151277004813958494336138091113750928205227193708413493468656237458559625383677469198792842803065140516449475049103397295663333398457912560844722016451981072763679204460085830934103016029697719314687754371023358724300850038450000000) (717379011367098067275391596642463318925554290831154749636236706079493178455950882808629958146345887308298262701419145398016575304159408082771650750835558872359646731752305076717361140696551337726275767518085847285195045093249390135670128188575418224666039812422440565085041354094607708491249133742548188596611620973862898583102945008161690711315473341744550343212341360203667397007394505921789455024222251166924121014910039653024346192669816444936244059759376736776200422644375869900438120474276537265019447056410599657160981596238422270354070461583341859056587990436860922238255105723682545478009291928818537575250174656277174043360779015246085048589952971202906253415703036197818942107125590031758306049031391147109769422211965291553933886385513126374833899982551190557675681444491402868271736257000056087812227333921) := by simp only [q11LiteralS005G035082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G035082FS48.v.lo = N3.frac (-174234308391) (549755813888) := by simp only [q11LiteralS005G035082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G035082FS48.v.hi = N3.frac (-348468616693) (1099511627776) := by simp only [q11LiteralS005G035082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G035082FS48.d.lo = N3.frac (33796467855) (1099511627776) := by simp only [q11LiteralS005G035082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G035082FS48.d.hi = N3.frac (33796468671) (1099511627776) := by simp only [q11LiteralS005G035082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G035082P00.g.lo = N3.frac (464668238635) (1099511627776) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G035082P00.g.hi = N3.frac (464668238637) (1099511627776) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G035082P00.l.lo = N3.frac (-1773999350785) (2199023255552) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G035082P00.l.hi = N3.frac (-443499837695) (549755813888) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G035082P00.a.lo = N3.frac (-1070800111201) (1099511627776) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G035082P00.a.hi = N3.frac (-1070800111199) (1099511627776) := by simp only [q11EdgeS005G035082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G035082PE.getD 0 dflt).g.lo = q11EdgeS005G035082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G035082PE.getD 0 dflt).g.lo = N3.frac (464668238635) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G035082PE.getD 0 dflt).g.hi = q11EdgeS005G035082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G035082PE.getD 0 dflt).g.hi = N3.frac (464668238637) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G035082PE.getD 0 dflt).l.lo = q11EdgeS005G035082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G035082PE.getD 0 dflt).l.lo = N3.frac (-1773999350785) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G035082PE.getD 0 dflt).l.hi = q11EdgeS005G035082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G035082PE.getD 0 dflt).l.hi = N3.frac (-443499837695) (549755813888) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G035082PE.getD 0 dflt).a.lo = q11EdgeS005G035082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G035082PE.getD 0 dflt).a.lo = N3.frac (-1070800111201) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G035082PE.getD 0 dflt).a.hi = q11EdgeS005G035082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G035082PE.getD 0 dflt).a.hi = N3.frac (-1070800111199) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (51444838657288481 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-14408522008485000 : Int) * 1 < (0 : Int) * 51444838657288481 := by decide +kernel
  have hBridge38 : q11EdgeS005G035082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (8397297846310710800285696 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-14408522008485000 : Int) * (-443499837695 : Int) * (8397297846310710800285696 : Int) = (1897321013119932575071875 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) = N3.frac (1897321013119932575071875) (8397297846310710800285696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-14408522008485000 : Int) * (-1773999350785 : Int) * (14141049573187236987681112064 : Int) = (3195088586102971782676340625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) = N3.frac (3195088586102971782676340625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (10288967731457696200 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-11494618052519062149 : Int) * 1 < (0 : Int) * 10288967731457696200 := by decide +kernel
  have hBridge52 : q11EdgeS005G035082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-11494618052519062149 : Int) * (-1070800111199 : Int) * (11312839658549789590144889651200 : Int) = (12308438288827444571216391906651 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi) = N3.frac (12308438288827444571216391906651) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-11494618052519062149 : Int) * (-1070800111201 : Int) * (11312839658549789590144889651200 : Int) = (12308438288850433807321430030949 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo) = N3.frac (12308438288850433807321430030949) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8397297846310710800285696 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((1897321013119932575071875 : Int) * 11312839658549789590144889651200 + (12308438288827444571216391906651 : Int) * 8397297846310710800285696) * (11312839658549789590144889651200 : Int) = (14864509157702617736353221906651 : Int) * 8397297846310710800285696 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) = N3.frac (14864509157702617736353221906651) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((3195088586102971782676340625 : Int) * 11312839658549789590144889651200 + (12308438288850433807321430030949 : Int) * 14141049573187236987681112064) * (11312839658549789590144889651200 : Int) = (14864509157732811233462502530949 : Int) * 14141049573187236987681112064 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) = N3.frac (14864509157732811233462502530949) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G035082P01.g.lo = N3.frac (8754955287) (17179869184) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G035082P01.g.hi = N3.frac (280158569185) (549755813888) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G035082P01.l.lo = N3.frac (-1298025556605) (2199023255552) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G035082P01.l.hi = N3.frac (-649012778301) (1099511627776) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G035082P01.a.lo = N3.frac (-1210577810523) (1099511627776) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G035082P01.a.hi = N3.frac (-1210577810521) (1099511627776) := by simp only [q11EdgeS005G035082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G035082PE.getD 1 dflt).g.lo = q11EdgeS005G035082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G035082PE.getD 1 dflt).g.lo = N3.frac (8754955287) (17179869184) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G035082PE.getD 1 dflt).g.hi = q11EdgeS005G035082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G035082PE.getD 1 dflt).g.hi = N3.frac (280158569185) (549755813888) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G035082PE.getD 1 dflt).l.lo = q11EdgeS005G035082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G035082PE.getD 1 dflt).l.lo = N3.frac (-1298025556605) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G035082PE.getD 1 dflt).l.hi = q11EdgeS005G035082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G035082PE.getD 1 dflt).l.hi = N3.frac (-649012778301) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G035082PE.getD 1 dflt).a.lo = q11EdgeS005G035082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G035082PE.getD 1 dflt).a.lo = N3.frac (-1210577810523) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G035082PE.getD 1 dflt).a.hi = q11EdgeS005G035082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G035082PE.getD 1 dflt).a.hi = N3.frac (-1210577810521) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-14408522008485000 : Int) * (-649012778301 : Int) * (7070524786593618493840556032 : Int) = (1168914362492244318235498125 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) = N3.frac (1168914362492244318235498125) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-14408522008485000 : Int) * (-1298025556605 : Int) * (14141049573187236987681112064 : Int) = (2337828724989891832224178125 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) = N3.frac (2337828724989891832224178125) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-11494618052519062149 : Int) * (-1210577810521 : Int) * (11312839658549789590144889651200 : Int) = (13915129554793687244952745069629 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi) = N3.frac (13915129554793687244952745069629) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-11494618052519062149 : Int) * (-1210577810523 : Int) * (11312839658549789590144889651200 : Int) = (13915129554816676481057783193927 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo) = N3.frac (13915129554816676481057783193927) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((1168914362492244318235498125 : Int) * 11312839658549789590144889651200 + (13915129554793687244952745069629 : Int) * 7070524786593618493840556032) * (11312839658549789590144889651200 : Int) = (15785392534781278154129542069629 : Int) * 7070524786593618493840556032 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) = N3.frac (15785392534781278154129542069629) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((2337828724989891832224178125 : Int) * 11312839658549789590144889651200 + (13915129554816676481057783193927 : Int) * 14141049573187236987681112064) * (11312839658549789590144889651200 : Int) = (15785392534808589946837125693927 : Int) * 14141049573187236987681112064 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) = N3.frac (15785392534808589946837125693927) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G035082P02.g.lo = N3.frac (628285324167) (1099511627776) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G035082P02.g.hi = N3.frac (314142662085) (549755813888) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G035082P02.l.lo = N3.frac (-887118732777) (2199023255552) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G035082P02.l.hi = N3.frac (-443559366387) (1099511627776) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G035082P02.a.lo = N3.frac (-651912349629) (549755813888) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G035082P02.a.hi = N3.frac (-162978087407) (137438953472) := by simp only [q11EdgeS005G035082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G035082PE.getD 2 dflt).g.lo = q11EdgeS005G035082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G035082PE.getD 2 dflt).g.lo = N3.frac (628285324167) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G035082PE.getD 2 dflt).g.hi = q11EdgeS005G035082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G035082PE.getD 2 dflt).g.hi = N3.frac (314142662085) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G035082PE.getD 2 dflt).l.lo = q11EdgeS005G035082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G035082PE.getD 2 dflt).l.lo = N3.frac (-887118732777) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G035082PE.getD 2 dflt).l.hi = q11EdgeS005G035082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G035082PE.getD 2 dflt).l.hi = N3.frac (-443559366387) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G035082PE.getD 2 dflt).a.lo = q11EdgeS005G035082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G035082PE.getD 2 dflt).a.lo = N3.frac (-651912349629) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G035082PE.getD 2 dflt).a.hi = q11EdgeS005G035082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G035082PE.getD 2 dflt).a.hi = N3.frac (-162978087407) (137438953472) := hBridge137.trans hBridge126
  have hInt139 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-14408522008485000 : Int) * (-443559366387 : Int) * (7070524786593618493840556032 : Int) = (798879361582093904724211875 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) = N3.frac (798879361582093904724211875) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-14408522008485000 : Int) * (-887118732777 : Int) * (14141049573187236987681112064 : Int) = (1597758723169591005201605625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) = N3.frac (1597758723169591005201605625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-11494618052519062149 : Int) * (-162978087407 : Int) * (1414104957318723698768111206400 : Int) = (1873370865673531827453387257643 : Int) * 10288967731457696200 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi) = N3.frac (1873370865673531827453387257643) (1414104957318723698768111206400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-11494618052519062149 : Int) * (-651912349629 : Int) * (5656419829274894795072444825600 : Int) = (7493483462705621927866068092721 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo) = N3.frac (7493483462705621927866068092721) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((798879361582093904724211875 : Int) * 1414104957318723698768111206400 + (1873370865673531827453387257643 : Int) * 7070524786593618493840556032) * (1414104957318723698768111206400 : Int) = (2033146737989950608398229632643 : Int) * 7070524786593618493840556032 * 1414104957318723698768111206400 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) = N3.frac (2033146737989950608398229632643) (1414104957318723698768111206400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((1597758723169591005201605625 : Int) * 5656419829274894795072444825600 + (7493483462705621927866068092721 : Int) * 14141049573187236987681112064) * (5656419829274894795072444825600 : Int) = (8132586951973458329946710342721 : Int) * 14141049573187236987681112064 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) = N3.frac (8132586951973458329946710342721) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G035082P03.g.lo = N3.frac (168089726631) (274877906944) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G035082P03.g.hi = N3.frac (672358906527) (1099511627776) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G035082P03.l.lo = N3.frac (-531508367257) (2199023255552) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G035082P03.l.hi = N3.frac (-531508367255) (2199023255552) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G035082P03.a.lo = N3.frac (-684794473589) (549755813888) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G035082P03.a.hi = N3.frac (-171198618397) (137438953472) := by simp only [q11EdgeS005G035082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G035082PE.getD 3 dflt).g.lo = q11EdgeS005G035082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G035082PE.getD 3 dflt).g.lo = N3.frac (168089726631) (274877906944) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G035082PE.getD 3 dflt).g.hi = q11EdgeS005G035082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G035082PE.getD 3 dflt).g.hi = N3.frac (672358906527) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G035082PE.getD 3 dflt).l.lo = q11EdgeS005G035082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G035082PE.getD 3 dflt).l.lo = N3.frac (-531508367257) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G035082PE.getD 3 dflt).l.hi = q11EdgeS005G035082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G035082PE.getD 3 dflt).l.hi = N3.frac (-531508367255) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G035082PE.getD 3 dflt).a.lo = q11EdgeS005G035082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G035082PE.getD 3 dflt).a.lo = N3.frac (-684794473589) (549755813888) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G035082PE.getD 3 dflt).a.hi = q11EdgeS005G035082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G035082PE.getD 3 dflt).a.hi = N3.frac (-171198618397) (137438953472) := hBridge185.trans hBridge174
  have hInt187 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-14408522008485000 : Int) * (-531508367255 : Int) * (14141049573187236987681112064 : Int) = (957281250910949450769834375 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) = N3.frac (957281250910949450769834375) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-14408522008485000 : Int) * (-531508367257 : Int) * (14141049573187236987681112064 : Int) = (957281250914551581271955625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) = N3.frac (957281250914551581271955625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-11494618052519062149 : Int) * (-171198618397 : Int) * (1414104957318723698768111206400 : Int) = (1967862729592478225414977755153 : Int) * 10288967731457696200 * 137438953472 := by decide +kernel
  have hBridge201 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi) = N3.frac (1967862729592478225414977755153) (1414104957318723698768111206400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-11494618052519062149 : Int) * (-684794473589 : Int) * (5656419829274894795072444825600 : Int) = (7871450918381407519712430082761 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge206 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo) = N3.frac (7871450918381407519712430082761) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((957281250910949450769834375 : Int) * 1414104957318723698768111206400 + (1967862729592478225414977755153 : Int) * 14141049573187236987681112064) * (1414104957318723698768111206400 : Int) = (2063590854683573170491961192653 : Int) * 14141049573187236987681112064 * 1414104957318723698768111206400 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) = N3.frac (2063590854683573170491961192653) (1414104957318723698768111206400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((957281250914551581271955625 : Int) * 5656419829274894795072444825600 + (7871450918381407519712430082761 : Int) * 14141049573187236987681112064) * (5656419829274894795072444825600 : Int) = (8254363418747228152221212332761 : Int) * 14141049573187236987681112064 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) = N3.frac (8254363418747228152221212332761) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G035082P04.g.lo = N3.frac (347825015185) (549755813888) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G035082P04.g.hi = N3.frac (695650030373) (1099511627776) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G035082P04.l.lo = N3.frac (-220426384797) (2199023255552) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G035082P04.l.hi = N3.frac (-110213192397) (1099511627776) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G035082P04.a.lo = N3.frac (-709070305073) (549755813888) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G035082P04.a.hi = N3.frac (-44316894067) (34359738368) := by simp only [q11EdgeS005G035082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G035082PE.getD 4 dflt).g.lo = q11EdgeS005G035082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G035082PE.getD 4 dflt).g.lo = N3.frac (347825015185) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G035082PE.getD 4 dflt).g.hi = q11EdgeS005G035082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G035082PE.getD 4 dflt).g.hi = N3.frac (695650030373) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G035082PE.getD 4 dflt).l.lo = q11EdgeS005G035082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G035082PE.getD 4 dflt).l.lo = N3.frac (-220426384797) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G035082PE.getD 4 dflt).l.hi = q11EdgeS005G035082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G035082PE.getD 4 dflt).l.hi = N3.frac (-110213192397) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G035082PE.getD 4 dflt).a.lo = q11EdgeS005G035082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G035082PE.getD 4 dflt).a.lo = N3.frac (-709070305073) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G035082PE.getD 4 dflt).a.hi = q11EdgeS005G035082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G035082PE.getD 4 dflt).a.hi = N3.frac (-44316894067) (34359738368) := hBridge233.trans hBridge222
  have hInt235 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-14408522008485000 : Int) * (-110213192397 : Int) * (7070524786593618493840556032 : Int) = (198501151034695771436068125 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) = N3.frac (198501151034695771436068125) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-14408522008485000 : Int) * (-220426384797 : Int) * (14141049573187236987681112064 : Int) = (397002302074794738625318125 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) = N3.frac (397002302074794738625318125) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (353526239329680924692027801600 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-11494618052519062149 : Int) * (-44316894067 : Int) * (353526239329680924692027801600 : Int) = (509405770574113119755422369983 : Int) * 10288967731457696200 * 34359738368 := by decide +kernel
  have hBridge249 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi) = N3.frac (509405770574113119755422369983) (353526239329680924692027801600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-11494618052519062149 : Int) * (-709070305073 : Int) * (5656419829274894795072444825600 : Int) = (8150492329197304534139276981877 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo) = N3.frac (8150492329197304534139276981877) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (353526239329680924692027801600 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (353526239329680924692027801600 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((198501151034695771436068125 : Int) * 353526239329680924692027801600 + (509405770574113119755422369983 : Int) * 7070524786593618493840556032) * (353526239329680924692027801600 : Int) = (519330828125847908327225776233 : Int) * 7070524786593618493840556032 * 353526239329680924692027801600 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) = N3.frac (519330828125847908327225776233) (353526239329680924692027801600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((397002302074794738625318125 : Int) * 5656419829274894795072444825600 + (8150492329197304534139276981877 : Int) * 14141049573187236987681112064) * (5656419829274894795072444825600 : Int) = (8309293250027222429589404231877 : Int) * 14141049573187236987681112064 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) = N3.frac (8309293250027222429589404231877) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G035082P05.g.lo = N3.frac (700654548801) (1099511627776) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G035082P05.g.hi = N3.frac (700654548803) (1099511627776) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G035082P05.l.lo = N3.frac (54954168705) (2199023255552) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G035082P05.l.hi = N3.frac (54954168707) (2199023255552) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G035082P05.a.lo = N3.frac (-1455321754309) (1099511627776) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G035082P05.a.hi = N3.frac (-1455321754307) (1099511627776) := by simp only [q11EdgeS005G035082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G035082PE.getD 5 dflt).g.lo = q11EdgeS005G035082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G035082PE.getD 5 dflt).g.lo = N3.frac (700654548801) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G035082PE.getD 5 dflt).g.hi = q11EdgeS005G035082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G035082PE.getD 5 dflt).g.hi = N3.frac (700654548803) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G035082PE.getD 5 dflt).l.lo = q11EdgeS005G035082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G035082PE.getD 5 dflt).l.lo = N3.frac (54954168705) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G035082PE.getD 5 dflt).l.hi = q11EdgeS005G035082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G035082PE.getD 5 dflt).l.hi = N3.frac (54954168707) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G035082PE.getD 5 dflt).a.lo = q11EdgeS005G035082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G035082PE.getD 5 dflt).a.lo = N3.frac (-1455321754309) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G035082PE.getD 5 dflt).a.hi = q11EdgeS005G035082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G035082PE.getD 5 dflt).a.hi = N3.frac (-1455321754307) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-14408522008485000 : Int) * (54954168707 : Int) * (14141049573187236987681112064 : Int) = (-98976043659100896934861875 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) = N3.frac (-98976043659100896934861875) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-14408522008485000 : Int) * (54954168705 : Int) * (14141049573187236987681112064 : Int) = (-98976043655498766432740625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) = N3.frac (-98976043655498766432740625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-11494618052519062149 : Int) * (-1455321754307 : Int) * (11312839658549789590144889651200 : Int) = (16728367709280953387241041425743 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi) = N3.frac (16728367709280953387241041425743) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-11494618052519062149 : Int) * (-1455321754309 : Int) * (11312839658549789590144889651200 : Int) = (16728367709303942623346079550041 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo) = N3.frac (16728367709303942623346079550041) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-98976043659100896934861875 : Int) * 11312839658549789590144889651200 + (16728367709280953387241041425743 : Int) * 14141049573187236987681112064) * (11312839658549789590144889651200 : Int) = (16649186874353672669693151925743 : Int) * 14141049573187236987681112064 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) = N3.frac (16649186874353672669693151925743) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-98976043655498766432740625 : Int) * 11312839658549789590144889651200 + (16728367709303942623346079550041 : Int) * 14141049573187236987681112064) * (11312839658549789590144889651200 : Int) = (16649186874379543610199887050041 : Int) * 14141049573187236987681112064 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) = N3.frac (16649186874379543610199887050041) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G035082P06.g.lo = N3.frac (689381828263) (1099511627776) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G035082P06.g.hi = N3.frac (689381828279) (1099511627776) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G035082P06.l.lo = N3.frac (301429885947) (2199023255552) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G035082P06.l.hi = N3.frac (301429885973) (2199023255552) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G035082P06.a.lo = N3.frac (-371161516757) (274877906944) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G035082P06.a.hi = N3.frac (-742323033513) (549755813888) := by simp only [q11EdgeS005G035082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G035082PE.getD 6 dflt).g.lo = q11EdgeS005G035082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G035082PE.getD 6 dflt).g.lo = N3.frac (689381828263) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G035082PE.getD 6 dflt).g.hi = q11EdgeS005G035082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G035082PE.getD 6 dflt).g.hi = N3.frac (689381828279) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G035082PE.getD 6 dflt).l.lo = q11EdgeS005G035082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G035082PE.getD 6 dflt).l.lo = N3.frac (301429885947) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G035082PE.getD 6 dflt).l.hi = q11EdgeS005G035082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G035082PE.getD 6 dflt).l.hi = N3.frac (301429885973) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G035082PE.getD 6 dflt).a.lo = q11EdgeS005G035082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G035082PE.getD 6 dflt).a.lo = N3.frac (-371161516757) (274877906944) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G035082PE.getD 6 dflt).a.hi = q11EdgeS005G035082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G035082PE.getD 6 dflt).a.hi = N3.frac (-742323033513) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-14408522008485000 : Int) * (301429885973 : Int) * (14141049573187236987681112064 : Int) = (-542894893257136811060113125 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) = N3.frac (-542894893257136811060113125) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-14408522008485000 : Int) * (301429885947 : Int) * (14141049573187236987681112064 : Int) = (-542894893210309114532536875 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) = N3.frac (-542894893210309114532536875) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-11494618052519062149 : Int) * (-742323033513 : Int) * (5656419829274894795072444825600 : Int) = (8532719741819242565703456799437 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge345 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi) = N3.frac (8532719741819242565703456799437) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-11494618052519062149 : Int) * (-371161516757 : Int) * (2828209914637447397536222412800 : Int) = (4266359870915368591877987930793 : Int) * 10288967731457696200 * 274877906944 := by decide +kernel
  have hBridge350 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo) = N3.frac (4266359870915368591877987930793) (2828209914637447397536222412800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-542894893257136811060113125 : Int) * 5656419829274894795072444825600 + (8532719741819242565703456799437 : Int) * 14141049573187236987681112064) * (5656419829274894795072444825600 : Int) = (8315561784516387841279411549437 : Int) * 14141049573187236987681112064 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) = N3.frac (8315561784516387841279411549437) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-542894893210309114532536875 : Int) * 2828209914637447397536222412800 + (4266359870915368591877987930793 : Int) * 14141049573187236987681112064) * (2828209914637447397536222412800 : Int) = (4157780892273306768971480555793 : Int) * 14141049573187236987681112064 * 2828209914637447397536222412800 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) = N3.frac (4157780892273306768971480555793) (2828209914637447397536222412800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G035082P07.g.lo = N3.frac (663469160601) (1099511627776) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G035082P07.g.hi = N3.frac (663469160605) (1099511627776) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G035082P07.l.lo = N3.frac (524185311197) (2199023255552) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G035082P07.l.hi = N3.frac (524185311201) (2199023255552) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G035082P07.a.lo = N3.frac (-1508334672439) (1099511627776) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G035082P07.a.hi = N3.frac (-1508334672437) (1099511627776) := by simp only [q11EdgeS005G035082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G035082PE.getD 7 dflt).g.lo = q11EdgeS005G035082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G035082PE.getD 7 dflt).g.lo = N3.frac (663469160601) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G035082PE.getD 7 dflt).g.hi = q11EdgeS005G035082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G035082PE.getD 7 dflt).g.hi = N3.frac (663469160605) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G035082PE.getD 7 dflt).l.lo = q11EdgeS005G035082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G035082PE.getD 7 dflt).l.lo = N3.frac (524185311197) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G035082PE.getD 7 dflt).l.hi = q11EdgeS005G035082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G035082PE.getD 7 dflt).l.hi = N3.frac (524185311201) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G035082PE.getD 7 dflt).a.lo = q11EdgeS005G035082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G035082PE.getD 7 dflt).a.lo = N3.frac (-1508334672439) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G035082PE.getD 7 dflt).a.hi = q11EdgeS005G035082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G035082PE.getD 7 dflt).a.hi = N3.frac (-1508334672437) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-14408522008485000 : Int) * (524185311201 : Int) * (14141049573187236987681112064 : Int) = (-944091949120520910942560625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) = N3.frac (-944091949120520910942560625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-14408522008485000 : Int) * (524185311197 : Int) * (14141049573187236987681112064 : Int) = (-944091949113316649938318125 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) = N3.frac (-944091949113316649938318125) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-11494618052519062149 : Int) * (-1508334672437 : Int) * (11312839658549789590144889651200 : Int) = (17337730955034766469210360287113 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi) = N3.frac (17337730955034766469210360287113) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-11494618052519062149 : Int) * (-1508334672439 : Int) * (11312839658549789590144889651200 : Int) = (17337730955057755705315398411411 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo) = N3.frac (17337730955057755705315398411411) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-944091949120520910942560625 : Int) * 11312839658549789590144889651200 + (17337730955034766469210360287113 : Int) * 14141049573187236987681112064) * (11312839658549789590144889651200 : Int) = (16582457395738349740456311787113 : Int) * 14141049573187236987681112064 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) = N3.frac (16582457395738349740456311787113) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-944091949113316649938318125 : Int) * 11312839658549789590144889651200 + (17337730955057755705315398411411 : Int) * 14141049573187236987681112064) * (11312839658549789590144889651200 : Int) = (16582457395767102385364743911411 : Int) * 14141049573187236987681112064 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) = N3.frac (16582457395767102385364743911411) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G035082P08.g.lo = N3.frac (312134616599) (549755813888) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G035082P08.g.hi = N3.frac (624269233201) (1099511627776) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G035082P08.l.lo = N3.frac (181801084923) (549755813888) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G035082P08.l.hi = N3.frac (363602169847) (1099511627776) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G035082P08.a.lo = N3.frac (-1527852914161) (1099511627776) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G035082P08.a.hi = N3.frac (-1527852914159) (1099511627776) := by simp only [q11EdgeS005G035082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G035082PE.getD 8 dflt).g.lo = q11EdgeS005G035082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G035082PE.getD 8 dflt).g.lo = N3.frac (312134616599) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G035082PE.getD 8 dflt).g.hi = q11EdgeS005G035082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G035082PE.getD 8 dflt).g.hi = N3.frac (624269233201) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G035082PE.getD 8 dflt).l.lo = q11EdgeS005G035082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G035082PE.getD 8 dflt).l.lo = N3.frac (181801084923) (549755813888) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G035082PE.getD 8 dflt).l.hi = q11EdgeS005G035082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G035082PE.getD 8 dflt).l.hi = N3.frac (363602169847) (1099511627776) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G035082PE.getD 8 dflt).a.lo = q11EdgeS005G035082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G035082PE.getD 8 dflt).a.lo = N3.frac (-1527852914161) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G035082PE.getD 8 dflt).a.hi = q11EdgeS005G035082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G035082PE.getD 8 dflt).a.hi = N3.frac (-1527852914159) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-14408522008485000 : Int) * (363602169847 : Int) * (7070524786593618493840556032 : Int) = (-654871233321675068143974375 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge431 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) = N3.frac (-654871233321675068143974375) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-14408522008485000 : Int) * (181801084923 : Int) * (3535262393296809246920278016 : Int) = (-327435616659937001446456875 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge436 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) = N3.frac (-327435616659937001446456875) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-11494618052519062149 : Int) * (-1527852914159 : Int) * (11312839658549789590144889651200 : Int) = (17562085688685898415247283067691 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi) = N3.frac (17562085688685898415247283067691) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-11494618052519062149 : Int) * (-1527852914161 : Int) * (11312839658549789590144889651200 : Int) = (17562085688708887651352321191989 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo) = N3.frac (17562085688708887651352321191989) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-654871233321675068143974375 : Int) * 11312839658549789590144889651200 + (17562085688685898415247283067691 : Int) * 7070524786593618493840556032) * (11312839658549789590144889651200 : Int) = (16514291715371218306216924067691 : Int) * 7070524786593618493840556032 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi)) = N3.frac (16514291715371218306216924067691) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-327435616659937001446456875 : Int) * 11312839658549789590144889651200 + (17562085688708887651352321191989 : Int) * 3535262393296809246920278016) * (11312839658549789590144889651200 : Int) = (16514291715397089246723659191989 : Int) * 3535262393296809246920278016 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo)) = N3.frac (16514291715397089246723659191989) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G035082F00.g.lo = N3.frac (-237462216291) (549755813888) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G035082F00.g.hi = N3.frac (-118731108145) (274877906944) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G035082F00.l.lo = N3.frac (-863261056513) (1099511627776) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G035082F00.l.hi = N3.frac (-1686056751) (2147483648) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G035082F00.a.lo = N3.frac (543341387551) (549755813888) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G035082F00.a.hi = N3.frac (16979418361) (17179869184) := by simp only [q11EdgeS005G035082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G035082FE.getD 0 dflt).g.lo = q11EdgeS005G035082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G035082FE.getD 0 dflt).g.lo = N3.frac (-237462216291) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G035082FE.getD 0 dflt).g.hi = q11EdgeS005G035082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G035082FE.getD 0 dflt).g.hi = N3.frac (-118731108145) (274877906944) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G035082FE.getD 0 dflt).l.lo = q11EdgeS005G035082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G035082FE.getD 0 dflt).l.lo = N3.frac (-863261056513) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G035082FE.getD 0 dflt).l.hi = q11EdgeS005G035082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G035082FE.getD 0 dflt).l.hi = N3.frac (-1686056751) (2147483648) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G035082FE.getD 0 dflt).a.lo = q11EdgeS005G035082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G035082FE.getD 0 dflt).a.lo = N3.frac (543341387551) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G035082FE.getD 0 dflt).a.hi = q11EdgeS005G035082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G035082FE.getD 0 dflt).a.hi = N3.frac (16979418361) (17179869184) := hBridge473.trans hBridge462
  have hInt475 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (13809618723815661120782336 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-14408522008485000 : Int) * (-1686056751 : Int) * (13809618723815661120782336 : Int) = (3036698225542276691529375 : Int) * 51444838657288481 * 2147483648 := by decide +kernel
  have hBridge479 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) = N3.frac (3036698225542276691529375) (13809618723815661120782336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-14408522008485000 : Int) * (-863261056513 : Int) * (7070524786593618493840556032 : Int) = (1554789491479446731314100625 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge484 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) = N3.frac (1554789491479446731314100625) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (176763119664840462346013900800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-11494618052519062149 : Int) * (16979418361 : Int) * (176763119664840462346013900800 : Int) = (-195171928813624226155230717789 : Int) * 10288967731457696200 * 17179869184 := by decide +kernel
  have hBridge489 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi) = N3.frac (-195171928813624226155230717789) (176763119664840462346013900800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-11494618052519062149 : Int) * (543341387551 : Int) * (5656419829274894795072444825600 : Int) = (-6245501722024480618914863907099 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge494 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo) = N3.frac (-6245501722024480618914863907099) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (13809618723815661120782336 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (176763119664840462346013900800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (176763119664840462346013900800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((3036698225542276691529375 : Int) * 176763119664840462346013900800 + (-195171928813624226155230717789 : Int) * 13809618723815661120782336) * (176763119664840462346013900800 : Int) = (-156302191526683084503654717789 : Int) * 13809618723815661120782336 * 176763119664840462346013900800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) = N3.frac (-156302191526683084503654717789) (176763119664840462346013900800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((1554789491479446731314100625 : Int) * 5656419829274894795072444825600 + (-6245501722024480618914863907099 : Int) * 7070524786593618493840556032) * (5656419829274894795072444825600 : Int) = (-5001670128840923233863583407099 : Int) * 7070524786593618493840556032 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) = N3.frac (-5001670128840923233863583407099) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G035082F01.g.lo = N3.frac (-309977309819) (549755813888) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G035082F01.g.hi = N3.frac (-619954619635) (1099511627776) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G035082F01.l.lo = N3.frac (745344156249) (2199023255552) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G035082F01.l.hi = N3.frac (745344156251) (2199023255552) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G035082F01.a.lo = N3.frac (764753876315) (549755813888) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G035082F01.a.hi = N3.frac (191188469079) (137438953472) := by simp only [q11EdgeS005G035082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G035082FE.getD 1 dflt).g.lo = q11EdgeS005G035082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G035082FE.getD 1 dflt).g.lo = N3.frac (-309977309819) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G035082FE.getD 1 dflt).g.hi = q11EdgeS005G035082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G035082FE.getD 1 dflt).g.hi = N3.frac (-619954619635) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G035082FE.getD 1 dflt).l.lo = q11EdgeS005G035082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G035082FE.getD 1 dflt).l.lo = N3.frac (745344156249) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G035082FE.getD 1 dflt).l.hi = q11EdgeS005G035082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G035082FE.getD 1 dflt).l.hi = N3.frac (745344156251) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G035082FE.getD 1 dflt).a.lo = q11EdgeS005G035082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G035082FE.getD 1 dflt).a.lo = N3.frac (764753876315) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G035082FE.getD 1 dflt).a.hi = q11EdgeS005G035082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G035082FE.getD 1 dflt).a.hi = N3.frac (191188469079) (137438953472) := hBridge521.trans hBridge510
  have hInt523 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-14408522008485000 : Int) * (745344156251 : Int) * (14141049573187236987681112064 : Int) = (-1342413459904777023473716875 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) = N3.frac (-1342413459904777023473716875) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-14408522008485000 : Int) * (745344156249 : Int) * (14141049573187236987681112064 : Int) = (-1342413459901174892971595625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) = N3.frac (-1342413459901174892971595625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-11494618052519062149 : Int) * (191188469079 : Int) * (1414104957318723698768111206400 : Int) = (-2197638428108955911732165790771 : Int) * 10288967731457696200 * 137438953472 := by decide +kernel
  have hBridge537 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi) = N3.frac (-2197638428108955911732165790771) (1414104957318723698768111206400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-11494618052519062149 : Int) * (764753876315 : Int) * (1131283965854978959014488965120 : Int) = (-1758110742484865805775228820187 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo) = N3.frac (-1758110742484865805775228820187) (1131283965854978959014488965120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-1342413459904777023473716875 : Int) * 1414104957318723698768111206400 + (-2197638428108955911732165790771 : Int) * 14141049573187236987681112064) * (1414104957318723698768111206400 : Int) = (-2331879774099433614079537478271 : Int) * 14141049573187236987681112064 * 1414104957318723698768111206400 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) = N3.frac (-2331879774099433614079537478271) (1414104957318723698768111206400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-1342413459901174892971595625 : Int) * 1131283965854978959014488965120 + (-1758110742484865805775228820187 : Int) * 14141049573187236987681112064) * (1131283965854978959014488965120 : Int) = (-1865503819276959797212956470187 : Int) * 14141049573187236987681112064 * 1131283965854978959014488965120 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) = N3.frac (-1865503819276959797212956470187) (1131283965854978959014488965120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G035082F02.g.lo = N3.frac (71819378739) (1099511627776) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G035082F02.g.hi = N3.frac (71819379111) (1099511627776) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G035082F02.l.lo = N3.frac (959854482857) (1099511627776) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G035082F02.l.hi = N3.frac (1919708966025) (2199023255552) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G035082F02.a.lo = N3.frac (805839680863) (549755813888) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G035082F02.a.hi = N3.frac (25182490027) (17179869184) := by simp only [q11EdgeS005G035082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G035082FE.getD 2 dflt).g.lo = q11EdgeS005G035082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G035082FE.getD 2 dflt).g.lo = N3.frac (71819378739) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G035082FE.getD 2 dflt).g.hi = q11EdgeS005G035082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G035082FE.getD 2 dflt).g.hi = N3.frac (71819379111) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G035082FE.getD 2 dflt).l.lo = q11EdgeS005G035082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G035082FE.getD 2 dflt).l.lo = N3.frac (959854482857) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G035082FE.getD 2 dflt).l.hi = q11EdgeS005G035082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G035082FE.getD 2 dflt).l.hi = N3.frac (1919708966025) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G035082FE.getD 2 dflt).a.lo = q11EdgeS005G035082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G035082FE.getD 2 dflt).a.lo = N3.frac (805839680863) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G035082FE.getD 2 dflt).a.hi = q11EdgeS005G035082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G035082FE.getD 2 dflt).a.hi = N3.frac (25182490027) (17179869184) := hBridge569.trans hBridge558
  have hInt571 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-14408522008485000 : Int) * (1919708966025 : Int) * (14141049573187236987681112064 : Int) = (-3457521110857149453340265625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) = N3.frac (-3457521110857149453340265625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-14408522008485000 : Int) * (959854482857 : Int) * (7070524786593618493840556032 : Int) = (-1728760555148509080130205625 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) = N3.frac (-1728760555148509080130205625) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (176763119664840462346013900800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-11494618052519062149 : Int) * (25182490027 : Int) * (176763119664840462346013900800 : Int) = (-289463104471735444794585688023 : Int) * 10288967731457696200 * 17179869184 := by decide +kernel
  have hBridge585 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi) = N3.frac (-289463104471735444794585688023) (176763119664840462346013900800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-11494618052519062149 : Int) * (805839680863 : Int) * (5656419829274894795072444825600 : Int) = (-9262819343084039615374222954587 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge590 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo) = N3.frac (-9262819343084039615374222954587) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (176763119664840462346013900800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (353526239329680924692027801600 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-3457521110857149453340265625 : Int) * 176763119664840462346013900800 + (-289463104471735444794585688023 : Int) * 14141049573187236987681112064) * (353526239329680924692027801600 : Int) = (-665364236714899625922678016671 : Int) * 14141049573187236987681112064 * 176763119664840462346013900800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) = N3.frac (-665364236714899625922678016671) (353526239329680924692027801600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-1728760555148509080130205625 : Int) * 5656419829274894795072444825600 + (-9262819343084039615374222954587 : Int) * 7070524786593618493840556032) * (5656419829274894795072444825600 : Int) = (-10645827787202846879478387454587 : Int) * 7070524786593618493840556032 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) = N3.frac (-10645827787202846879478387454587) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G035082F03.g.lo = N3.frac (1233910716941) (1099511627776) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G035082F03.g.hi = N3.frac (616955358709) (549755813888) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G035082F03.l.lo = N3.frac (2684733874857) (2199023255552) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G035082F03.l.hi = N3.frac (1342366937569) (1099511627776) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G035082F03.a.lo = N3.frac (1645670700839) (1099511627776) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G035082F03.a.hi = N3.frac (1645670700841) (1099511627776) := by simp only [q11EdgeS005G035082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G035082FE.getD 3 dflt).g.lo = q11EdgeS005G035082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G035082FE.getD 3 dflt).g.lo = N3.frac (1233910716941) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G035082FE.getD 3 dflt).g.hi = q11EdgeS005G035082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G035082FE.getD 3 dflt).g.hi = N3.frac (616955358709) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G035082FE.getD 3 dflt).l.lo = q11EdgeS005G035082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G035082FE.getD 3 dflt).l.lo = N3.frac (2684733874857) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G035082FE.getD 3 dflt).l.hi = q11EdgeS005G035082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G035082FE.getD 3 dflt).l.hi = N3.frac (1342366937569) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G035082FE.getD 3 dflt).a.lo = q11EdgeS005G035082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G035082FE.getD 3 dflt).a.lo = N3.frac (1645670700839) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G035082FE.getD 3 dflt).a.hi = q11EdgeS005G035082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G035082FE.getD 3 dflt).a.hi = N3.frac (1645670700841) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-14408522008485000 : Int) * (1342366937569 : Int) * (7070524786593618493840556032 : Int) = (-2417690445428193310409120625 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) = N3.frac (-2417690445428193310409120625) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-14408522008485000 : Int) * (2684733874857 : Int) * (14141049573187236987681112064 : Int) = (-4835380890350287285270205625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) = N3.frac (-4835380890350287285270205625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-11494618052519062149 : Int) * (1645670700841 : Int) * (11312839658549789590144889651200 : Int) = (-18916356146388655552256865567309 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi) = N3.frac (-18916356146388655552256865567309) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-11494618052519062149 : Int) * (1645670700839 : Int) * (11312839658549789590144889651200 : Int) = (-18916356146365666316151827443011 : Int) * 10288967731457696200 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo) = N3.frac (-18916356146365666316151827443011) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-2417690445428193310409120625 : Int) * 11312839658549789590144889651200 + (-18916356146388655552256865567309 : Int) * 7070524786593618493840556032) * (11312839658549789590144889651200 : Int) = (-22784660859073764848911458567309 : Int) * 7070524786593618493840556032 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)) = N3.frac (-22784660859073764848911458567309) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (185456387845078517871227699200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-4835380890350287285270205625 : Int) * 11312839658549789590144889651200 + (-18916356146365666316151827443011 : Int) * 14141049573187236987681112064) * (185456387845078517871227699200 : Int) = (-373519030469604854825704785951 : Int) * 14141049573187236987681112064 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)) = N3.frac (-373519030469604854825704785951) (185456387845078517871227699200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G035082F04.g.lo = N3.frac (2724184821225) (1099511627776) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G035082F04.g.hi = N3.frac (2724184821231) (1099511627776) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G035082F04.l.lo = N3.frac (813023985745) (549755813888) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G035082F04.l.hi = N3.frac (1626047971491) (1099511627776) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G035082F04.a.lo = N3.frac (832106869543) (549755813888) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G035082F04.a.hi = N3.frac (104013358693) (68719476736) := by simp only [q11EdgeS005G035082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G035082FE.getD 4 dflt).g.lo = q11EdgeS005G035082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G035082FE.getD 4 dflt).g.lo = N3.frac (2724184821225) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G035082FE.getD 4 dflt).g.hi = q11EdgeS005G035082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G035082FE.getD 4 dflt).g.hi = N3.frac (2724184821231) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G035082FE.getD 4 dflt).l.lo = q11EdgeS005G035082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G035082FE.getD 4 dflt).l.lo = N3.frac (813023985745) (549755813888) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G035082FE.getD 4 dflt).l.hi = q11EdgeS005G035082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G035082FE.getD 4 dflt).l.hi = N3.frac (1626047971491) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G035082FE.getD 4 dflt).a.lo = q11EdgeS005G035082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G035082FE.getD 4 dflt).a.lo = N3.frac (832106869543) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G035082FE.getD 4 dflt).a.hi = q11EdgeS005G035082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G035082FE.getD 4 dflt).a.hi = N3.frac (104013358693) (68719476736) := hBridge665.trans hBridge654
  have hInt667 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-14408522008485000 : Int) * (1626047971491 : Int) * (7070524786593618493840556032 : Int) = (-2928618498010057917512641875 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.hi) = N3.frac (-2928618498010057917512641875) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-14408522008485000 : Int) * (813023985745 : Int) * (3535262393296809246920278016 : Int) = (-1464309249004128426130790625 : Int) * 51444838657288481 * 549755813888 := by decide +kernel
  have hBridge676 : (q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.lo) = N3.frac (-1464309249004128426130790625) (3535262393296809246920278016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (707052478659361849384055603200 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-11494618052519062149 : Int) * (104013358693 : Int) * (707052478659361849384055603200 : Int) = (-1195593830535698323523896411257 : Int) * 10288967731457696200 * 68719476736 := by decide +kernel
  have hBridge681 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.hi) = N3.frac (-1195593830535698323523896411257) (707052478659361849384055603200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-11494618052519062149 : Int) * (832106869543 : Int) * (5656419829274894795072444825600 : Int) = (-9564750644274091970138652227907 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.lo) = N3.frac (-9564750644274091970138652227907) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (707052478659361849384055603200 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (707052478659361849384055603200 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-2928618498010057917512641875 : Int) * 707052478659361849384055603200 + (-1195593830535698323523896411257 : Int) * 7070524786593618493840556032) * (707052478659361849384055603200 : Int) = (-1488455680336704115275160598757 : Int) * 7070524786593618493840556032 * 707052478659361849384055603200 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.hi)) = N3.frac (-1488455680336704115275160598757) (707052478659361849384055603200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (3535262393296809246920278016 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-1464309249004128426130790625 : Int) * 5656419829274894795072444825600 + (-9564750644274091970138652227907 : Int) * 3535262393296809246920278016) * (5656419829274894795072444825600 : Int) = (-11907645442680697451947917227907 : Int) * 3535262393296809246920278016 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.lo)) = N3.frac (-11907645442680697451947917227907) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G035082E0.g.lo = N3.frac (176520710691) (1099511627776) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G035082E0.g.hi = N3.frac (176520710693) (1099511627776) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G035082E0.l.lo = N3.frac (-2817229860561) (2199023255552) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G035082E0.l.hi = N3.frac (-1408614930279) (1099511627776) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G035082E0.a.lo = N3.frac (-243746006451) (549755813888) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G035082E0.a.hi = N3.frac (-121873003225) (274877906944) := by simp only [q11EdgeS005G035082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-14408522008485000 : Int) * (-1408614930279 : Int) * (7070524786593618493840556032 : Int) = (2537007403050691915177164375 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) = N3.frac (2537007403050691915177164375) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-14408522008485000 : Int) * (-2817229860561 : Int) * (14141049573187236987681112064 : Int) = (5074014806106787026107510625 : Int) * 51444838657288481 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) = N3.frac (5074014806106787026107510625) (14141049573187236987681112064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (113128396585497895901448896512 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-11494618052519062149 : Int) * (-121873003225 : Int) * (113128396585497895901448896512 : Int) = (56035344919391955226362097221 : Int) * 10288967731457696200 * 274877906944 := by decide +kernel
  have hBridge717 : (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi) = N3.frac (56035344919391955226362097221) (113128396585497895901448896512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-11494618052519062149 : Int) * (-243746006451 : Int) * (5656419829274894795072444825600 : Int) = (2801767245981092379370623923199 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo) = N3.frac (2801767245981092379370623923199) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (113128396585497895901448896512 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (113128396585497895901448896512 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((2537007403050691915177164375 : Int) * 113128396585497895901448896512 + (56035344919391955226362097221 : Int) * 7070524786593618493840556032) * (113128396585497895901448896512 : Int) = (96627463368203025869196727221 : Int) * 7070524786593618493840556032 * 113128396585497895901448896512 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)) = N3.frac (96627463368203025869196727221) (113128396585497895901448896512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (14141049573187236987681112064 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((5074014806106787026107510625 : Int) * 5656419829274894795072444825600 + (2801767245981092379370623923199 : Int) * 14141049573187236987681112064) * (5656419829274894795072444825600 : Int) = (4831373168423807189813628173199 : Int) * 14141049573187236987681112064 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)) = N3.frac (4831373168423807189813628173199) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G035082E2.g.lo = N3.frac (163158477137) (1099511627776) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G035082E2.g.hi = N3.frac (40789619285) (274877906944) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G035082E2.l.lo = N3.frac (208348938627) (274877906944) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G035082E2.l.hi = N3.frac (833395754509) (1099511627776) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G035082E2.a.lo = N3.frac (-399386986829) (274877906944) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G035082E2.a.hi = N3.frac (-798773973657) (549755813888) := by simp only [q11EdgeS005G035082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-14408522008485000 : Int) * (833395754509 : Int) * (7070524786593618493840556032 : Int) = (-1501000133827611084376108125 : Int) * 51444838657288481 * 1099511627776 := by decide +kernel
  have hBridge743 : (q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) = N3.frac (-1501000133827611084376108125) (7070524786593618493840556032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-14408522008485000 : Int) * (208348938627 : Int) * (1767631196648404623460139008 : Int) = (-375250033456452504781261875 : Int) * 51444838657288481 * 274877906944 := by decide +kernel
  have hBridge748 : (q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) = N3.frac (-375250033456452504781261875) (1767631196648404623460139008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-11494618052519062149 : Int) * (-798773973657 : Int) * (5656419829274894795072444825600 : Int) = (9181601737480137991495671808893 : Int) * 10288967731457696200 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi) = N3.frac (9181601737480137991495671808893) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-11494618052519062149 : Int) * (-399386986829 : Int) * (2828209914637447397536222412800 : Int) = (4590800868745816304774095435521 : Int) * 10288967731457696200 * 274877906944 := by decide +kernel
  have hBridge758 : (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo) = N3.frac (4590800868745816304774095435521) (2828209914637447397536222412800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (7070524786593618493840556032 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-1501000133827611084376108125 : Int) * 5656419829274894795072444825600 + (9181601737480137991495671808893 : Int) * 7070524786593618493840556032) * (5656419829274894795072444825600 : Int) = (7980801630418049123994785308893 : Int) * 7070524786593618493840556032 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi)) = N3.frac (7980801630418049123994785308893) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (1767631196648404623460139008 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-375250033456452504781261875 : Int) * 2828209914637447397536222412800 + (4590800868745816304774095435521 : Int) * 1767631196648404623460139008) * (2828209914637447397536222412800 : Int) = (3990400815215492297124076435521 : Int) * 1767631196648404623460139008 * 2828209914637447397536222412800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo)) = N3.frac (3990400815215492297124076435521) (2828209914637447397536222412800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((14864509157702617736353221906651 : Int) * 11312839658549789590144889651200 - (15785392534808589946837125693927 : Int) * 11312839658549789590144889651200) * (2828209914637447397536222412800 : Int) = (-230220844276493052620975946819 : Int) * 11312839658549789590144889651200 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))) = N3.frac (-230220844276493052620975946819) (2828209914637447397536222412800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (4636409696126962946780692480 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((14864509157732811233462502530949 : Int) * 11312839658549789590144889651200 - (15785392534781278154129542069629 : Int) * 11312839658549789590144889651200) * (4636409696126962946780692480 : Int) = (-377411220101830705191409647 : Int) * 11312839658549789590144889651200 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))) = N3.frac (-377411220101830705191409647) (4636409696126962946780692480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (88381559832420231173006950400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-230220844276493052620975946819 : Int) * (88381559832420231173006950400000000000000 : Int) = (-537181969978483789448943875911 : Int) * 93750000000 * 2828209914637447397536222412800 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)))) = N3.frac (-537181969978483789448943875911) (88381559832420231173006950400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (4636409696126962946780692480 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (144887803003967592086896640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-377411220101830705191409647 : Int) * (144887803003967592086896640000000000000 : Int) = (-880626180237604978779955843 : Int) * 93750000000 * 4636409696126962946780692480 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)))) = N3.frac (-880626180237604978779955843) (144887803003967592086896640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (88381559832420231173006950400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (88381559832420231173006950400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 88381559832420231173006950400000000000000 + (-537181969978483789448943875911 : Int) * 1) * (88381559832420231173006950400000000000000 : Int) = (-537181969978483789448943875911 : Int) * 1 * 88381559832420231173006950400000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) = N3.frac (-537181969978483789448943875911) (88381559832420231173006950400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (144887803003967592086896640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (144887803003967592086896640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 144887803003967592086896640000000000000 + (-880626180237604978779955843 : Int) * 1) * (144887803003967592086896640000000000000 : Int) = (-880626180237604978779955843 : Int) * 1 * 144887803003967592086896640000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) = N3.frac (-880626180237604978779955843) (144887803003967592086896640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (185456387845078517871227699200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((15785392534781278154129542069629 : Int) * 5656419829274894795072444825600 - (8132586951973458329946710342721 : Int) * 11312839658549789590144889651200) * (185456387845078517871227699200 : Int) = (-7865268346977680422358665833 : Int) * 11312839658549789590144889651200 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))) = N3.frac (-7865268346977680422358665833) (185456387845078517871227699200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((15785392534808589946837125693927 : Int) * 1414104957318723698768111206400 - (2033146737989950608398229632643 : Int) * 11312839658549789590144889651200) * (11312839658549789590144889651200 : Int) = (-479781369111014920348711367217 : Int) * 11312839658549789590144889651200 * 1414104957318723698768111206400 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))) = N3.frac (-479781369111014920348711367217) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (185456387845078517871227699200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-7865268346977680422358665833 : Int) * (1 : Int) = (0 : Int) * 1 * 185456387845078517871227699200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-479781369111014920348711367217 : Int) * (1 : Int) = (0 : Int) * 1 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (88381559832420231173006950400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (88381559832420231173006950400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-537181969978483789448943875911 : Int) * 1 + (0 : Int) * 88381559832420231173006950400000000000000) * (88381559832420231173006950400000000000000 : Int) = (-537181969978483789448943875911 : Int) * 88381559832420231173006950400000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) = N3.frac (-537181969978483789448943875911) (88381559832420231173006950400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (144887803003967592086896640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (144887803003967592086896640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-880626180237604978779955843 : Int) * 1 + (0 : Int) * 144887803003967592086896640000000000000) * (144887803003967592086896640000000000000 : Int) = (-880626180237604978779955843 : Int) * 144887803003967592086896640000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) = N3.frac (-880626180237604978779955843) (144887803003967592086896640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((2033146737989950608398229632643 : Int) * 5656419829274894795072444825600 - (8254363418747228152221212332761 : Int) * 1414104957318723698768111206400) * (5656419829274894795072444825600 : Int) = (-121776466787425718628293802189 : Int) * 1414104957318723698768111206400 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))) = N3.frac (-121776466787425718628293802189) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((8132586951973458329946710342721 : Int) * 1414104957318723698768111206400 - (2063590854683573170491961192653 : Int) * 5656419829274894795072444825600) * (5656419829274894795072444825600 : Int) = (-121776466760834352021134427891 : Int) * 5656419829274894795072444825600 * 1414104957318723698768111206400 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))) = N3.frac (-121776466760834352021134427891) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (28282099146374473975362224128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-121776466787425718628293802189 : Int) * (28282099146374473975362224128000000000000 : Int) = (-174875319345051853398523703977191995939 : Int) * 15000000000 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)))) = N3.frac (-174875319345051853398523703977191995939) (28282099146374473975362224128000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (28282099146374473975362224128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-121776466760834352021134427891 : Int) * (28282099146374473975362224128000000000000 : Int) = (-174875319306865709146484138983598234141 : Int) * 15000000000 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)))) = N3.frac (-174875319306865709146484138983598234141) (28282099146374473975362224128000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (88381559832420231173006950400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (28282099146374473975362224128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-537181969978483789448943875911 : Int) * 28282099146374473975362224128000000000000 + (-174875319345051853398523703977191995939 : Int) * 88381559832420231173006950400000000000000) * (707052478659361849384055603200000000000000 : Int) = (-4371882987923752094790962915021350905763 : Int) * 88381559832420231173006950400000000000000 * 28282099146374473975362224128000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) = N3.frac (-4371882987923752094790962915021350905763) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (144887803003967592086896640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (28282099146374473975362224128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (141410495731872369876811120640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-880626180237604978779955843 : Int) * 28282099146374473975362224128000000000000 + (-174875319306865709146484138983598234141 : Int) * 144887803003967592086896640000000000000) * (141410495731872369876811120640000000000000 : Int) = (-874376597393819697644323154207228073473 : Int) * 144887803003967592086896640000000000000 * 28282099146374473975362224128000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) = N3.frac (-874376597393819697644323154207228073473) (141410495731872369876811120640000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((2063590854683573170491961192653 : Int) * 5656419829274894795072444825600 - (8309293250027222429589404231877 : Int) * 1414104957318723698768111206400) * (1131283965854978959014488965120 : Int) = (-10985966258585949524311892253 : Int) * 1414104957318723698768111206400 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))) = N3.frac (-10985966258585949524311892253) (1131283965854978959014488965120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (353526239329680924692027801600 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((8254363418747228152221212332761 : Int) * 353526239329680924692027801600 - (519330828125847908327225776233 : Int) * 5656419829274894795072444825600) * (5656419829274894795072444825600 : Int) = (-54929831266338381014400086967 : Int) * 5656419829274894795072444825600 * 353526239329680924692027801600 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))) = N3.frac (-54929831266338381014400086967) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (141410495731872369876811120640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-10985966258585949524311892253 : Int) * (141410495731872369876811120640000000000000 : Int) = (-757808783172190869973594075699373301279 : Int) * 375000000000 * 1131283965854978959014488965120 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)))) = N3.frac (-757808783172190869973594075699373301279) (141410495731872369876811120640000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-54929831266338381014400086967 : Int) * (707052478659361849384055603200000000000000 : Int) = (-3789043914026689552658333027697770861181 : Int) * 375000000000 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)))) = N3.frac (-3789043914026689552658333027697770861181) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (141410495731872369876811120640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-4371882987923752094790962915021350905763 : Int) * 141410495731872369876811120640000000000000 + (-757808783172190869973594075699373301279 : Int) * 707052478659361849384055603200000000000000) * (353526239329680924692027801600000000000000 : Int) = (-4080463451892353222329466646759108706079 : Int) * 707052478659361849384055603200000000000000 * 141410495731872369876811120640000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) = N3.frac (-4080463451892353222329466646759108706079) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (141410495731872369876811120640000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-874376597393819697644323154207228073473 : Int) * 707052478659361849384055603200000000000000 + (-3789043914026689552658333027697770861181 : Int) * 141410495731872369876811120640000000000000) * (353526239329680924692027801600000000000000 : Int) = (-4080463450497894020439974399366955614273 : Int) * 141410495731872369876811120640000000000000 * 707052478659361849384055603200000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) = N3.frac (-4080463450497894020439974399366955614273) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (353526239329680924692027801600 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (2262567931709957918028977930240 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((519330828125847908327225776233 : Int) * 11312839658549789590144889651200 - (16649186874379543610199887050041 : Int) * 353526239329680924692027801600) * (2262567931709957918028977930240 : Int) = (-6120074870482108745732442117 : Int) * 353526239329680924692027801600 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))) = N3.frac (-6120074870482108745732442117) (2262567931709957918028977930240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((8309293250027222429589404231877 : Int) * 11312839658549789590144889651200 - (16649186874353672669693151925743 : Int) * 5656419829274894795072444825600) * (11312839658549789590144889651200 : Int) = (-30600374299227810514343461989 : Int) * 5656419829274894795072444825600 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))) = N3.frac (-30600374299227810514343461989) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (2262567931709957918028977930240 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (5656419829274894795072444825600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-6120074870482108745732442117 : Int) * (5656419829274894795072444825600000000000 : Int) = (-10642981229340692645012355498379587643 : Int) * 7500000000 * 2262567931709957918028977930240 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)))) = N3.frac (-10642981229340692645012355498379587643) (5656419829274894795072444825600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (28282099146374473975362224128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-30600374299227810514343461989 : Int) * (28282099146374473975362224128000000000000 : Int) = (-53214906054217203938426644069811923931 : Int) * 7500000000 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)))) = N3.frac (-53214906054217203938426644069811923931) (28282099146374473975362224128000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (5656419829274894795072444825600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-4080463451892353222329466646759108706079 : Int) * 5656419829274894795072444825600000000000 + (-10642981229340692645012355498379587643 : Int) * 353526239329680924692027801600000000000000) * (707052478659361849384055603200000000000000 : Int) = (-9491299557452293025285477730815665867533 : Int) * 353526239329680924692027801600000000000000 * 5656419829274894795072444825600000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) = N3.frac (-9491299557452293025285477730815665867533) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (28282099146374473975362224128000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-4080463450497894020439974399366955614273 : Int) * 28282099146374473975362224128000000000000 + (-53214906054217203938426644069811923931 : Int) * 353526239329680924692027801600000000000000) * (707052478659361849384055603200000000000000 : Int) = (-9491299552351218139340614900479209326821 : Int) * 353526239329680924692027801600000000000000 * 28282099146374473975362224128000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) = N3.frac (-9491299552351218139340614900479209326821) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((16649186874353672669693151925743 : Int) * 2828209914637447397536222412800 - (4157780892273306768971480555793 : Int) * 11312839658549789590144889651200) * (11312839658549789590144889651200 : Int) = (18063305260445593807229702571 : Int) * 11312839658549789590144889651200 * 2828209914637447397536222412800 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))) = N3.frac (18063305260445593807229702571) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((16649186874379543610199887050041 : Int) * 5656419829274894795072444825600 - (8315561784516387841279411549437 : Int) * 11312839658549789590144889651200) * (11312839658549789590144889651200 : Int) = (18063305346767927641063951167 : Int) * 11312839658549789590144889651200 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))) = N3.frac (18063305346767927641063951167) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (18063305260445593807229702571 : Int) * (353526239329680924692027801600000000000000 : Int) = (484185100394024882024146160734956112067 : Int) * 93750000000 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)))) = N3.frac (484185100394024882024146160734956112067) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (18063305346767927641063951167 : Int) * (353526239329680924692027801600000000000000 : Int) = (484185102707886452259854177459288045559 : Int) * 93750000000 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)))) = N3.frac (484185102707886452259854177459288045559) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-9491299557452293025285477730815665867533 : Int) * 353526239329680924692027801600000000000000 + (484185100394024882024146160734956112067 : Int) * 707052478659361849384055603200000000000000) * (707052478659361849384055603200000000000000 : Int) = (-8522929356664243261237185409345753643399 : Int) * 707052478659361849384055603200000000000000 * 353526239329680924692027801600000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))))) = N3.frac (-8522929356664243261237185409345753643399) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-9491299552351218139340614900479209326821 : Int) * 353526239329680924692027801600000000000000 + (484185102707886452259854177459288045559 : Int) * 707052478659361849384055603200000000000000) * (707052478659361849384055603200000000000000 : Int) = (-8522929346935445234820906545560633235703 : Int) * 707052478659361849384055603200000000000000 * 353526239329680924692027801600000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))))) = N3.frac (-8522929346935445234820906545560633235703) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((8315561784516387841279411549437 : Int) * 11312839658549789590144889651200 - (16582457395767102385364743911411 : Int) * 5656419829274894795072444825600) * (11312839658549789590144889651200 : Int) = (48666173265673297194079187463 : Int) * 5656419829274894795072444825600 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo))) = N3.frac (48666173265673297194079187463) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((4157780892273306768971480555793 : Int) * 11312839658549789590144889651200 - (16582457395738349740456311787113 : Int) * 2828209914637447397536222412800) * (11312839658549789590144889651200 : Int) = (48666173354877335429610436059 : Int) * 2828209914637447397536222412800 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi))) = N3.frac (48666173354877335429610436059) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (48666173265673297194079187463 : Int) * (353526239329680924692027801600000000000000 : Int) = (1520817914536068479559750175820723604179 : Int) * 93750000000 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)))) = N3.frac (1520817914536068479559750175820723604179) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (48666173354877335429610436059 : Int) * (353526239329680924692027801600000000000000 : Int) = (1520817917323694674390367015033879854647 : Int) * 93750000000 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)))) = N3.frac (1520817917323694674390367015033879854647) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-8522929356664243261237185409345753643399 : Int) * 353526239329680924692027801600000000000000 + (1520817914536068479559750175820723604179 : Int) * 707052478659361849384055603200000000000000) * (707052478659361849384055603200000000000000 : Int) = (-5481293527592106302117685057704306435041 : Int) * 707052478659361849384055603200000000000000 * 353526239329680924692027801600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo))))) = N3.frac (-5481293527592106302117685057704306435041) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-8522929346935445234820906545560633235703 : Int) * 353526239329680924692027801600000000000000 + (1520817917323694674390367015033879854647 : Int) * 707052478659361849384055603200000000000000) * (707052478659361849384055603200000000000000 : Int) = (-5481293512288055886040172515492873526409 : Int) * 707052478659361849384055603200000000000000 * 353526239329680924692027801600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi))))) = N3.frac (-5481293512288055886040172515492873526409) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((16582457395738349740456311787113 : Int) * 11312839658549789590144889651200 - (16514291715397089246723659191989 : Int) * 11312839658549789590144889651200) * (2828209914637447397536222412800 : Int) = (17041420085315123433163148781 : Int) * 11312839658549789590144889651200 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))) = N3.frac (17041420085315123433163148781) (2828209914637447397536222412800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (282820991463744739753622241280 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((16582457395767102385364743911411 : Int) * 11312839658549789590144889651200 - (16514291715371218306216924067691 : Int) * 11312839658549789590144889651200) * (282820991463744739753622241280 : Int) = (1704142009897101978695496093 : Int) * 11312839658549789590144889651200 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))) = N3.frac (1704142009897101978695496093) (282820991463744739753622241280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (88381559832420231173006950400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (17041420085315123433163148781 : Int) * (88381559832420231173006950400000000000000 : Int) = (532544377660417133924576691595195617073 : Int) * 93750000000 * 2828209914637447397536222412800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo)))) = N3.frac (532544377660417133924576691595195617073) (88381559832420231173006950400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (282820991463744739753622241280 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (8838155983242023117300695040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (1704142009897101978695496093 : Int) * (8838155983242023117300695040000000000000 : Int) = (53254437808716389497601885580018167969 : Int) * 93750000000 * 282820991463744739753622241280 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi)))) = N3.frac (53254437808716389497601885580018167969) (8838155983242023117300695040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (88381559832420231173006950400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-5481293527592106302117685057704306435041 : Int) * 88381559832420231173006950400000000000000 + (532544377660417133924576691595195617073 : Int) * 707052478659361849384055603200000000000000) * (707052478659361849384055603200000000000000 : Int) = (-1220938506308769230721071524942741498457 : Int) * 707052478659361849384055603200000000000000 * 88381559832420231173006950400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))))) = N3.frac (-1220938506308769230721071524942741498457) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (8838155983242023117300695040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-5481293512288055886040172515492873526409 : Int) * 8838155983242023117300695040000000000000 + (53254437808716389497601885580018167969 : Int) * 707052478659361849384055603200000000000000) * (707052478659361849384055603200000000000000 : Int) = (-1220938487590744726232021669091420088889 : Int) * 707052478659361849384055603200000000000000 * 8838155983242023117300695040000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))))) = N3.frac (-1220938487590744726232021669091420088889) (707052478659361849384055603200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-2331879774099433614079537478271 : Int) * 5656419829274894795072444825600 - (-5001670128840923233863583407099 : Int) * 1414104957318723698768111206400) * (1131283965854978959014488965120 : Int) = (-865169793511362244490913301197 : Int) * 1414104957318723698768111206400 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo))) = N3.frac (-865169793511362244490913301197) (1131283965854978959014488965120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (176763119664840462346013900800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-1865503819276959797212956470187 : Int) * 176763119664840462346013900800 - (-156302191526683084503654717789 : Int) * 1131283965854978959014488965120) * (5656419829274894795072444825600 : Int) = (-4325848967530940281947831381687 : Int) * 1131283965854978959014488965120 * 176763119664840462346013900800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi))) = N3.frac (-4325848967530940281947831381687) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (70705247865936184938405560320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-865169793511362244490913301197 : Int) * (70705247865936184938405560320000000000000 : Int) = (-42078727069856583996542144328175887275609 : Int) * 187500000000 * 1131283965854978959014488965120 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)))) = N3.frac (-42078727069856583996542144328175887275609) (70705247865936184938405560320000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-4325848967530940281947831381687 : Int) * (353526239329680924692027801600000000000000 : Int) = (-210393635348024651082446454929232180698139 : Int) * 187500000000 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)))) = N3.frac (-210393635348024651082446454929232180698139) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (70705247865936184938405560320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (70705247865936184938405560320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 70705247865936184938405560320000000000000 + (-42078727069856583996542144328175887275609 : Int) * 1) * (70705247865936184938405560320000000000000 : Int) = (-42078727069856583996542144328175887275609 : Int) * 1 * 70705247865936184938405560320000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo))))) = N3.frac (-42078727069856583996542144328175887275609) (70705247865936184938405560320000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 353526239329680924692027801600000000000000 + (-210393635348024651082446454929232180698139 : Int) * 1) * (353526239329680924692027801600000000000000 : Int) = (-210393635348024651082446454929232180698139 : Int) * 1 * 353526239329680924692027801600000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi))))) = N3.frac (-210393635348024651082446454929232180698139) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (353526239329680924692027801600 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-665364236714899625922678016671 : Int) * 1131283965854978959014488965120 - (-1865503819276959797212956470187 : Int) * 353526239329680924692027801600) * (5656419829274894795072444825600 : Int) = (-1318308691053595028698065915801 : Int) * 353526239329680924692027801600 * 1131283965854978959014488965120 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo))) = N3.frac (-1318308691053595028698065915801) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (1414104957318723698768111206400 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-10645827787202846879478387454587 : Int) * 1414104957318723698768111206400 - (-2331879774099433614079537478271 : Int) * 5656419829274894795072444825600) * (5656419829274894795072444825600 : Int) = (-1318308690805112423160237541503 : Int) * 5656419829274894795072444825600 * 1414104957318723698768111206400 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi))) = N3.frac (-1318308690805112423160237541503) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (565641982927489479507244482560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-1318308691053595028698065915801 : Int) * (565641982927489479507244482560000000000000 : Int) = (-28654699519034754668447792356120367849127 : Int) * 300000000000 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)))) = N3.frac (-28654699519034754668447792356120367849127) (565641982927489479507244482560000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (565641982927489479507244482560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-1318308690805112423160237541503 : Int) * (565641982927489479507244482560000000000000 : Int) = (-28654699513633747722416935716944205238081 : Int) * 300000000000 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)))) = N3.frac (-28654699513633747722416935716944205238081) (565641982927489479507244482560000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (70705247865936184938405560320000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (565641982927489479507244482560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (565641982927489479507244482560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-42078727069856583996542144328175887275609 : Int) * 565641982927489479507244482560000000000000 + (-28654699519034754668447792356120367849127 : Int) * 70705247865936184938405560320000000000000) * (565641982927489479507244482560000000000000 : Int) = (-365284516077887426640784946981527466053999 : Int) * 70705247865936184938405560320000000000000 * 565641982927489479507244482560000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo))))) = N3.frac (-365284516077887426640784946981527466053999) (565641982927489479507244482560000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (565641982927489479507244482560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (2828209914637447397536222412800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-210393635348024651082446454929232180698139 : Int) * 565641982927489479507244482560000000000000 + (-28654699513633747722416935716944205238081 : Int) * 353526239329680924692027801600000000000000) * (2828209914637447397536222412800000000000000 : Int) = (-1826422580352365947271656318018578471775517 : Int) * 353526239329680924692027801600000000000000 * 565641982927489479507244482560000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi))))) = N3.frac (-1826422580352365947271656318018578471775517) (2828209914637447397536222412800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (2262567931709957918028977930240 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-22784660859073764848911458567309 : Int) * 5656419829274894795072444825600 - (-10645827787202846879478387454587 : Int) * 11312839658549789590144889651200) * (2262567931709957918028977930240 : Int) = (-298601056933614217990936731627 : Int) * 11312839658549789590144889651200 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo))) = N3.frac (-298601056933614217990936731627) (2262567931709957918028977930240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (185456387845078517871227699200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (353526239329680924692027801600 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-373519030469604854825704785951 : Int) * 353526239329680924692027801600 - (-665364236714899625922678016671 : Int) * 185456387845078517871227699200) * (11312839658549789590144889651200 : Int) = (-1493005283769108114842295409539 : Int) * 185456387845078517871227699200 * 353526239329680924692027801600 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi))) = N3.frac (-1493005283769108114842295409539) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (2262567931709957918028977930240 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-298601056933614217990936731627 : Int) * (1131283965854978959014488965120000000000000 : Int) = (-665635082769182809131374758196547534303 : Int) * 500000000000 * 2262567931709957918028977930240 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)))) = N3.frac (-665635082769182809131374758196547534303) (1131283965854978959014488965120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (5656419829274894795072444825600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-1493005283769108114842295409539 : Int) * (5656419829274894795072444825600000000000000 : Int) = (-3328175411841965029232598038557325160471 : Int) * 500000000000 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)))) = N3.frac (-3328175411841965029232598038557325160471) (5656419829274894795072444825600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (565641982927489479507244482560000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-365284516077887426640784946981527466053999 : Int) * 1131283965854978959014488965120000000000000 + (-665635082769182809131374758196547534303 : Int) * 565641982927489479507244482560000000000000) * (1131283965854978959014488965120000000000000 : Int) = (-731234667238544036090701268721251479642301 : Int) * 565641982927489479507244482560000000000000 * 1131283965854978959014488965120000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo))))) = N3.frac (-731234667238544036090701268721251479642301) (1131283965854978959014488965120000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (2828209914637447397536222412800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (5656419829274894795072444825600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-1826422580352365947271656318018578471775517 : Int) * 5656419829274894795072444825600000000000000 + (-3328175411841965029232598038557325160471 : Int) * 2828209914637447397536222412800000000000000) * (1131283965854978959014488965120000000000000 : Int) = (-731234667223314771914509046815142853742301 : Int) * 2828209914637447397536222412800000000000000 * 5656419829274894795072444825600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi))))) = N3.frac (-731234667223314771914509046815142853742301) (1131283965854978959014488965120000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (707052478659361849384055603200 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (185456387845078517871227699200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-1488455680336704115275160598757 : Int) * 185456387845078517871227699200 - (-373519030469604854825704785951 : Int) * 707052478659361849384055603200) * (11312839658549789590144889651200 : Int) = (-1030630026741369700034577637101 : Int) * 707052478659361849384055603200 * 185456387845078517871227699200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo))) = N3.frac (-1030630026741369700034577637101) (11312839658549789590144889651200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (2262567931709957918028977930240 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-11907645442680697451947917227907 : Int) * 11312839658549789590144889651200 - (-22784660859073764848911458567309 : Int) * 5656419829274894795072444825600) * (2262567931709957918028977930240 : Int) = (-206126005257526010996875177701 : Int) * 5656419829274894795072444825600 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi))) = N3.frac (-206126005257526010996875177701) (2262567931709957918028977930240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-1030630026741369700034577637101 : Int) * (1 : Int) = (0 : Int) * 1 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (2262567931709957918028977930240 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-206126005257526010996875177701 : Int) * (1 : Int) = (0 : Int) * 1 * 2262567931709957918028977930240 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-731234667238544036090701268721251479642301 : Int) * 1 + (0 : Int) * 1131283965854978959014488965120000000000000) * (1131283965854978959014488965120000000000000 : Int) = (-731234667238544036090701268721251479642301 : Int) * 1131283965854978959014488965120000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo))))) = N3.frac (-731234667238544036090701268721251479642301) (1131283965854978959014488965120000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-731234667223314771914509046815142853742301 : Int) * 1 + (0 : Int) * 1131283965854978959014488965120000000000000) * (1131283965854978959014488965120000000000000 : Int) = (-731234667223314771914509046815142853742301 : Int) * 1131283965854978959014488965120000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi))))) = N3.frac (-731234667223314771914509046815142853742301) (1131283965854978959014488965120000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((14864509157702617736353221906651 : Int) * 11312839658549789590144889651200 - (16514291715397089246723659191989 : Int) * 11312839658549789590144889651200) * (5656419829274894795072444825600 : Int) = (-824891278847235755185218642669 : Int) * 11312839658549789590144889651200 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))) = N3.frac (-824891278847235755185218642669) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (11312839658549789590144889651200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((14864509157732811233462502530949 : Int) * 11312839658549789590144889651200 - (16514291715371218306216924067691 : Int) * 11312839658549789590144889651200) * (5656419829274894795072444825600 : Int) = (-824891278819203536377210768371 : Int) * 11312839658549789590144889651200 * 11312839658549789590144889651200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))) = N3.frac (-824891278819203536377210768371) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (113128396585497895901448896512 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (707052478659361849384055603200 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((96627463368203025869196727221 : Int) * 2828209914637447397536222412800 - (3990400815215492297124076435521 : Int) * 113128396585497895901448896512) * (707052478659361849384055603200 : Int) = (-393678557752604162598539563749 : Int) * 113128396585497895901448896512 * 2828209914637447397536222412800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo))) = N3.frac (-393678557752604162598539563749) (707052478659361849384055603200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((4831373168423807189813628173199 : Int) * 5656419829274894795072444825600 - (7980801630418049123994785308893 : Int) * 5656419829274894795072444825600) * (2828209914637447397536222412800 : Int) = (-1574714230997120967090578567847 : Int) * 5656419829274894795072444825600 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi))) = N3.frac (-1574714230997120967090578567847) (2828209914637447397536222412800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (707052478659361849384055603200 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-824891278847235755185218642669 : Int) * 707052478659361849384055603200 + (-393678557752604162598539563749 : Int) * 5656419829274894795072444825600) * (5656419829274894795072444825600 : Int) = (-3974319740868069055973535152661 : Int) * 5656419829274894795072444825600 * 707052478659361849384055603200 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo)))) = N3.frac (-3974319740868069055973535152661) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (2828209914637447397536222412800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-824891278819203536377210768371 : Int) * 2828209914637447397536222412800 + (-1574714230997120967090578567847 : Int) * 5656419829274894795072444825600) * (1131283965854978959014488965120 : Int) = (-794863948162689094111673580813 : Int) * 5656419829274894795072444825600 * 2828209914637447397536222412800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi)))) = N3.frac (-794863948162689094111673580813) (1131283965854978959014488965120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (674297789248811578163200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-14408522008485000 : Int) * (157148464642155793327314923 : Int) * (674297789248811578163200000000000000000 : Int) = (-452855422279225719614552435071214624331 : Int) * 51444838657288481 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G035082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-452855422279225719614552435071214624331) (674297789248811578163200000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (5394382313990492625305600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-14408522008485000 : Int) * (1257187716482548928405104471 : Int) * (5394382313990492625305600000000000000000 : Int) = (-3622843376347161325071160068043834687287 : Int) * 51444838657288481 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G035082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-3622843376347161325071160068043834687287) (5394382313990492625305600000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (176763119664840462346013900800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-156302191526683084503654717789 : Int) * 5656419829274894795072444825600 - (4831373168423807189813628173199 : Int) * 176763119664840462346013900800) * (5656419829274894795072444825600 : Int) = (-9833043297277665893930579142447 : Int) * 176763119664840462346013900800 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo))) = N3.frac (-9833043297277665893930579142447) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (113128396585497895901448896512 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-5001670128840923233863583407099 : Int) * 113128396585497895901448896512 - (96627463368203025869196727221 : Int) * 5656419829274894795072444825600) * (5656419829274894795072444825600 : Int) = (-9833043297251074527323419768149 : Int) * 5656419829274894795072444825600 * 113128396585497895901448896512 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi))) = N3.frac (-9833043297251074527323419768149) (5656419829274894795072444825600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (674297789248811578163200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (172620234047695764009779200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-452855422279225719614552435071214624331 : Int) * 5656419829274894795072444825600 + (-9833043297277665893930579142447 : Int) * 674297789248811578163200000000000000000) * (172620234047695764009779200000000000000000 : Int) = (-416011655134660552956999835684352770000611 : Int) * 674297789248811578163200000000000000000 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)))) = N3.frac (-416011655134660552956999835684352770000611) (172620234047695764009779200000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (5394382313990492625305600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (172620234047695764009779200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-3622843376347161325071160068043834687287 : Int) * 5656419829274894795072444825600 + (-9833043297251074527323419768149 : Int) * 5394382313990492625305600000000000000000) * (172620234047695764009779200000000000000000 : Int) = (-416011655073476427030067032094059204133809 : Int) * 5394382313990492625305600000000000000000 * 5656419829274894795072444825600 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)))) = N3.frac (-416011655073476427030067032094059204133809) (172620234047695764009779200000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (172620234047695764009779200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (172620234047695764009779200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-416011655134660552956999835684352770000611 : Int) * 1 + (0 : Int) * 172620234047695764009779200000000000000000) * (172620234047695764009779200000000000000000 : Int) = (-416011655134660552956999835684352770000611 : Int) * 172620234047695764009779200000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)))) + (0 : Rat)) = N3.frac (-416011655134660552956999835684352770000611) (172620234047695764009779200000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (172620234047695764009779200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (172620234047695764009779200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-416011655073476427030067032094059204133809 : Int) * 1 + (0 : Int) * 172620234047695764009779200000000000000000) * (172620234047695764009779200000000000000000 : Int) = (-416011655073476427030067032094059204133809 : Int) * 172620234047695764009779200000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)))) + (0 : Rat)) = N3.frac (-416011655073476427030067032094059204133809) (172620234047695764009779200000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (5656419829274894795072444825600 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (172620234047695764009779200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (5394382313990492625305600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-3974319740868069055973535152661 : Int) * 172620234047695764009779200000000000000000 - (-416011655073476427030067032094059204133809 : Int) * 5656419829274894795072444825600) * (5394382313990492625305600000000000000000 : Int) = (9210157558993917946765614848134166718537 : Int) * 5656419829274894795072444825600 * 172620234047695764009779200000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)))) + (0 : Rat))) = N3.frac (9210157558993917946765614848134166718537) (5394382313990492625305600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (1131283965854978959014488965120 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (172620234047695764009779200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (86310117023847882004889600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-794863948162689094111673580813 : Int) * 172620234047695764009779200000000000000000 - (-416011655134660552956999835684352770000611 : Int) * 1131283965854978959014488965120) * (86310117023847882004889600000000000000000 : Int) = (147362520975328239879403727899778313711243 : Int) * 1131283965854978959014488965120 * 172620234047695764009779200000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)))) + (0 : Rat))) = N3.frac (147362520975328239879403727899778313711243) (86310117023847882004889600000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-1220938506308769230721071524942741498457 : Int) * (353526239329680924692027801600000000000000 : Int) = (-1220938506308769230721071524942741498457 : Int) * 1 * 707052478659361849384055603200000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo)))))) = N3.frac (-1220938506308769230721071524942741498457) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (707052478659361849384055603200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-1220938487590744726232021669091420088889 : Int) * (353526239329680924692027801600000000000000 : Int) = (-1220938487590744726232021669091420088889 : Int) * 1 * 707052478659361849384055603200000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi)))))) = N3.frac (-1220938487590744726232021669091420088889) (353526239329680924692027801600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (5394382313990492625305600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (44190779916210115586503475200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((9210157558993917946765614848134166718537 : Int) * 353526239329680924692027801600000000000000 - (-1220938487590744726232021669091420088889 : Int) * 5394382313990492625305600000000000000000) * (44190779916210115586503475200000000000000000 : Int) = (75602228034227018910682919544551521269366229 : Int) * 5394382313990492625305600000000000000000 * 353526239329680924692027801600000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))))))) = N3.frac (75602228034227018910682919544551521269366229) (44190779916210115586503475200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (86310117023847882004889600000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (353526239329680924692027801600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (44190779916210115586503475200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((147362520975328239879403727899778313711243 : Int) * 353526239329680924692027801600000000000000 - (-1220938506308769230721071524942741498457 : Int) * 86310117023847882004889600000000000000000) * (44190779916210115586503475200000000000000000 : Int) = (75602228052656654972094842625304339307463541 : Int) * 86310117023847882004889600000000000000000 * 353526239329680924692027801600000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))))))) = N3.frac (75602228052656654972094842625304339307463541) (44190779916210115586503475200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (44190779916210115586503475200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((75602228034227018910682919544551521269366229 : Int) * 1131283965854978959014488965120000000000000 - (-731234667223314771914509046815142853742301 : Int) * 44190779916210115586503475200000000000000000) * (707052478659361849384055603200000000000000000 : Int) = (1666657315562204035017494866972288623898797789 : Int) * 44190779916210115586503475200000000000000000 * 1131283965854978959014488965120000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)))))) = N3.frac (1666657315562204035017494866972288623898797789) (707052478659361849384055603200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (44190779916210115586503475200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (1131283965854978959014488965120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((75602228052656654972094842625304339307463541 : Int) * 1131283965854978959014488965120000000000000 - (-731234667238544036090701268721251479642301 : Int) * 44190779916210115586503475200000000000000000) * (707052478659361849384055603200000000000000000 : Int) = (1666657315866596502110205774955651603695854781 : Int) * 44190779916210115586503475200000000000000000 * 1131283965854978959014488965120000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)))))) = N3.frac (1666657315866596502110205774955651603695854781) (707052478659361849384055603200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (33796467855 : Int) * (549755813888 : Int) = (33796467855 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G035082FS48.d.lo) = N3.frac (33796467855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (33796468671 : Int) * (549755813888 : Int) = (33796468671 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G035082FS48.d.hi) = N3.frac (33796468671) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((1666657315562204035017494866972288623898797789 : Int) * 549755813888 - (33796468671 : Int) * 707052478659361849384055603200000000000000000) * (707052478659361849384055603200000000000000000 : Int) = (1623190968613061538669352898197288623898797789 : Int) * 707052478659361849384055603200000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G035082FS48.d.hi)) = N3.frac (1623190968613061538669352898197288623898797789) (707052478659361849384055603200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((1666657315866596502110205774955651603695854781 : Int) * 549755813888 - (33796467855 : Int) * 707052478659361849384055603200000000000000000) * (707052478659361849384055603200000000000000000 : Int) = (1623190969966928714370748818580651603695854781 : Int) * 707052478659361849384055603200000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G035082FS48.d.lo)) = N3.frac (1623190969966928714370748818580651603695854781) (707052478659361849384055603200000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G035082D.lo = N3.frac (1623190968613061538669352898197288623898797789) (707052478659361849384055603200000000000000000) := by simp only [q11EdgeS005G035082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G035082D.hi = N3.frac (1623190969966928714370748818580651603695854781) (707052478659361849384055603200000000000000000) := by simp only [q11EdgeS005G035082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (1623190968613061538669352898197288623898797789 : Int) * 707052478659361849384055603200000000000000000 = (1623190968613061538669352898197288623898797789 : Int) * 707052478659361849384055603200000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.lo)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G035082FS48.d.hi)) = q11EdgeS005G035082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (707052478659361849384055603200000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (1623190969966928714370748818580651603695854781 : Int) * 707052478659361849384055603200000000000000000 = (1623190969966928714370748818580651603695854781 : Int) * 707052478659361849384055603200000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E2.l.hi) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E2.a.hi)))) - (((q11EdgeS005G035082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * q11EdgeS005G035082E0.l.lo) + (q11EdgeS005G035082Yp * q11EdgeS005G035082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 0 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 5 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 6 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 7 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082PE.getD 8 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 0 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 1 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 2 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 4 dflt).l.hi) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G035082Xp * (q11EdgeS005G035082FE.getD 3 dflt).l.lo) + (q11EdgeS005G035082Yp * (q11EdgeS005G035082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G035082FS48.d.lo)) = q11EdgeS005G035082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G035082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S = q11EdgeS005G035082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S q11EdgeS005G035082X q11EdgeS005G035082Y q11EdgeS005G035082PE q11EdgeS005G035082FE q11EdgeS005G035082E0 q11EdgeS005G035082E2 q11LiteralS005G035082FS48 q11EdgeS005G035082W
    q11EdgeS005G035082X_exact q11EdgeS005G035082Y_exact q11EdgeS005G035082PE_exact q11EdgeS005G035082FE_exact q11EdgeS005G035082E0_exact q11EdgeS005G035082E2_exact q11LiteralS005G035082FS48_exact q11EdgeS005G035082WCore_exact
theorem q11EdgeS005G035082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S = (q11EdgeS005G035082W, q11EdgeS005G035082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G035082C q11LiteralS005G035082S q11EdgeS005G035082X q11EdgeS005G035082Y q11EdgeS005G035082Xp q11EdgeS005G035082Yp q11EdgeS005G035082PE q11EdgeS005G035082FE q11EdgeS005G035082E0 q11EdgeS005G035082E2 q11LiteralS005G035082FS48 q11EdgeS005G035082W q11EdgeS005G035082D
    q11EdgeS005G035082X_exact q11EdgeS005G035082Y_exact q11EdgeS005G035082Xp_exact q11EdgeS005G035082Yp_exact q11EdgeS005G035082PE_exact q11EdgeS005G035082FE_exact q11EdgeS005G035082E0_exact q11EdgeS005G035082E2_exact q11LiteralS005G035082FS48_exact q11EdgeS005G035082WCore_exact q11EdgeS005G035082DCore_exact
def q11EdgeS005G035082TAtanMagnitude : Rat := ((225432559 : Rat) / 25000000)
def q11EdgeS005G035082TAtanReduced : Rat := ((25000000 : Rat) / 225432559)
def q11EdgeS005G035082TAtanRatio : Rat := ((25000000 : Rat) / 225432559)
def q11EdgeS005G035082TAtanDown : Rat := ((121933543301 : Rat) / 1099511627776)
def q11EdgeS005G035082TAtanUp : Rat := ((60966771651 : Rat) / 549755813888)
def q11EdgeS005G035082TAtanIndex : Nat := 0
theorem q11EdgeS005G035082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G035082T = q11EdgeS005G035082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G035082T = N3.frac (225432559) (25000000) := by simp only [q11LiteralS005G035082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (25000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 25000000 ≤ (225432559 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G035082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G035082TAtanMagnitude = N3.frac (225432559) (25000000) := by simp only [q11EdgeS005G035082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (225432559 : Int) * 25000000 = (225432559 : Int) * 25000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G035082T = q11EdgeS005G035082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G035082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G035082TAtanMagnitude = q11EdgeS005G035082TAtanReduced := by
  have hBridge1 : q11EdgeS005G035082TAtanMagnitude = N3.frac (225432559) (25000000) := by simp only [q11EdgeS005G035082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G035082TAtanReduced = N3.frac (25000000) (225432559) := by simp only [q11EdgeS005G035082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (25000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 25000000 < (225432559 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G035082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (25000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 25000000 * (225432559 : Int) = (25000000 : Int) * 1 * (225432559 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G035082TAtanMagnitude) = N3.frac (25000000) (225432559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G035082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G035082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G035082TAtanMagnitude) = N3.frac (25000000) (225432559) := hBridge14.trans hBridge13
  have hInt16 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25000000 : Int) * 225432559 = (25000000 : Int) * 225432559 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G035082TAtanMagnitude) = q11EdgeS005G035082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G035082TAtanIndex_exact : atIdx q11EdgeS005G035082TAtanReduced = q11EdgeS005G035082TAtanIndex := by
  have hBridge1 : q11EdgeS005G035082TAtanReduced = N3.frac (25000000) (225432559) := by simp only [q11EdgeS005G035082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt26 : 0 < (225432559 : Int) := by decide +kernel
  have hInt27 : 0 < (8 : Int) := by decide +kernel
  have hInt28 : (25000000 : Int) * 8 < (1 : Int) * 225432559 := by decide +kernel
  have hBridge29 : q11EdgeS005G035082TAtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt26 hInt27 hInt28
  simp only [atIdx, if_pos hBridge29, q11EdgeS005G035082TAtanIndex]
theorem q11EdgeS005G035082TAtanRatio_exact : (q11EdgeS005G035082TAtanReduced - (q11EdgeS005G035082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G035082TAtanReduced * ((q11EdgeS005G035082TAtanIndex : Rat) / 4)) = q11EdgeS005G035082TAtanRatio := by
  have hBridge1 : q11EdgeS005G035082TAtanReduced = N3.frac (25000000) (225432559) := by simp only [q11EdgeS005G035082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G035082TAtanRatio = N3.frac (25000000) (225432559) := by simp only [q11EdgeS005G035082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge5 : (q11EdgeS005G035082TAtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G035082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G035082TAtanIndex : Rat) = N3.frac (0) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G035082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((25000000 : Int) * 1 - (0 : Int) * 225432559) * (225432559 : Int) = (25000000 : Int) * 225432559 * 1 := by decide +kernel
  have hBridge18 : (q11EdgeS005G035082TAtanReduced - ((q11EdgeS005G035082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (25000000) (225432559) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (25000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 225432559 * 1 := by decide +kernel
  have hBridge23 : (q11EdgeS005G035082TAtanReduced * ((q11EdgeS005G035082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G035082TAtanReduced * ((q11EdgeS005G035082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (25000000 : Int) * 1 * (225432559 : Int) = (25000000 : Int) * 225432559 * (1 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G035082TAtanReduced - ((q11EdgeS005G035082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082TAtanReduced * ((q11EdgeS005G035082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (25000000) (225432559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (225432559 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (25000000 : Int) * 225432559 = (25000000 : Int) * 225432559 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G035082TAtanReduced - ((q11EdgeS005G035082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G035082TAtanReduced * ((q11EdgeS005G035082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G035082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G035082TAtanDown_exact : rdn q11EdgeS005G035082TAtanRatio = q11EdgeS005G035082TAtanDown := by
  have hBridge1 : q11EdgeS005G035082TAtanRatio = N3.frac (25000000) (225432559) := by simp only [q11EdgeS005G035082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (225432559 : Nat) := by decide +kernel
  have hInt3 : (121933543301 : Int) * 225432559 ≤ (25000000 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (25000000 : Int) * 1099511627776 < ((121933543301 : Int)+1) * 225432559 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G035082TAtanRatio * (1099511627776 : Rat)⌋ = (121933543301 : Int) := N3.floor_mul (121933543301 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G035082TAtanRatio) = N3.frac (121933543301) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (121933543301 : Int) * 1099511627776 = (121933543301 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G035082TAtanRatio) = q11EdgeS005G035082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G035082TAtanUp_exact : rup q11EdgeS005G035082TAtanRatio = q11EdgeS005G035082TAtanUp := by
  have hBridge1 : q11EdgeS005G035082TAtanRatio = N3.frac (25000000) (225432559) := by simp only [q11EdgeS005G035082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G035082TAtanRatio) = N3.frac (-25000000) (225432559) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (25000000) (225432559))
  have hInt3 : 0 < (225432559 : Nat) := by decide +kernel
  have hInt4 : (-121933543302 : Int) * 225432559 ≤ (-25000000 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-25000000 : Int) * 1099511627776 < ((-121933543302 : Int)+1) * 225432559 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G035082TAtanRatio) * (1099511627776 : Rat)⌋ = (-121933543302 : Int) := N3.floor_mul (-121933543302 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G035082TAtanRatio) = N3.frac (121933543302) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G035082TAtanUp = N3.frac (60966771651) (549755813888) := by simp only [q11EdgeS005G035082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (121933543302 : Int) * 549755813888 = (60966771651 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G035082TAtanRatio) = q11EdgeS005G035082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G035082TAtanH0 : Rat := ((8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G035082TAtanH1 : Rat := ((2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G035082TAtanH2 : Rat := ((1213770863410216754969652277698651379999308842342008072199773667865563962093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G035082TAtanH3 : Rat := ((143318586161634615331325273437312664408713458627535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G035082TAtanH4 : Rat := ((13164373914923489343978527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G035082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G035082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G035082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G035082TAtanP1 : Rat := ((14867788981936841976601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G035082TAtanP2 : Rat := ((221051149211402555995170888156283668631513201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G035082TAtanP3 : Rat := ((3286541840689767757137370173107997211860972811903040708942464609801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G035082TAtanP4 : Rat := ((48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G035082TAtanP5 : Rat := ((726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G035082TAtanP6 : Rat := ((10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G035082TAtanH6_exact : hsum (-q11EdgeS005G035082TAtanDown ^ 2) 6 0 = q11EdgeS005G035082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G035082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G035082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G035082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G035082TAtanH5_exact : hsum (-q11EdgeS005G035082TAtanDown ^ 2) 5 1 = q11EdgeS005G035082TAtanH5 := by
  have hBridge1 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (-14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G035082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-14867788981936841976601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH6)) = q11EdgeS005G035082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G035082TAtanDown ^ 2) 5 0 q11EdgeS005G035082TAtanH6 q11EdgeS005G035082TAtanH5
    q11EdgeS005G035082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f7f4336af21e4d17 : q11EdgeS005G035082TAtanH4 = N3.frac (13164373914923489343978527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanH4_exact : hsum (-q11EdgeS005G035082TAtanDown ^ 2) 4 2 = q11EdgeS005G035082TAtanH4 := by
  have hBridge1 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (-14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G035082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-14867788981936841976601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14867788981936841976601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH5) = N3.frac (-14867788981936841976601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14867788981936841976601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13164373914923489343978527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH5)) = N3.frac (13164373914923489343978527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082TAtanH4 = N3.frac (13164373914923489343978527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7f4336af21e4d17
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13164373914923489343978527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13164373914923489343978527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH5)) = q11EdgeS005G035082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G035082TAtanDown ^ 2) 4 1 q11EdgeS005G035082TAtanH5 q11EdgeS005G035082TAtanH4
    q11EdgeS005G035082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_21b2fe9fd4f3cbc0 : q11EdgeS005G035082TAtanH3 = N3.frac (143318586161634615331325273437312664408713458627535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanH3_exact : hsum (-q11EdgeS005G035082TAtanDown ^ 2) 3 3 = q11EdgeS005G035082TAtanH3 := by
  have hBridge1 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (-14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082TAtanH4 = N3.frac (13164373914923489343978527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7f4336af21e4d17
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-14867788981936841976601 : Int) * (13164373914923489343978527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-195725133446396224405646428799907791031980446727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH4) = N3.frac (-195725133446396224405646428799907791031980446727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-195725133446396224405646428799907791031980446727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143318586161634615331325273437312664408713458627535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH4)) = N3.frac (143318586161634615331325273437312664408713458627535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082TAtanH3 = N3.frac (143318586161634615331325273437312664408713458627535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21b2fe9fd4f3cbc0
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (143318586161634615331325273437312664408713458627535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143318586161634615331325273437312664408713458627535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH4)) = q11EdgeS005G035082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G035082TAtanDown ^ 2) 3 2 q11EdgeS005G035082TAtanH4 q11EdgeS005G035082TAtanH3
    q11EdgeS005G035082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_0d57cfca32468c25 : q11EdgeS005G035082TAtanH2 = N3.frac (1213770863410216754969652277698651379999308842342008072199773667865563962093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanH2_exact : hsum (-q11EdgeS005G035082TAtanDown ^ 2) 2 4 = q11EdgeS005G035082TAtanH2 := by
  have hBridge1 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (-14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082TAtanH3 = N3.frac (143318586161634615331325273437312664408713458627535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_21b2fe9fd4f3cbc0
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-14867788981936841976601 : Int) * (143318586161634615331325273437312664408713458627535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2130830496240717086314578063238230293827499638559173155699885926044308535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH3) = N3.frac (-2130830496240717086314578063238230293827499638559173155699885926044308535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2130830496240717086314578063238230293827499638559173155699885926044308535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213770863410216754969652277698651379999308842342008072199773667865563962093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH3)) = N3.frac (1213770863410216754969652277698651379999308842342008072199773667865563962093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082TAtanH2 = N3.frac (1213770863410216754969652277698651379999308842342008072199773667865563962093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d57cfca32468c25
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1213770863410216754969652277698651379999308842342008072199773667865563962093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213770863410216754969652277698651379999308842342008072199773667865563962093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH3)) = q11EdgeS005G035082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G035082TAtanDown ^ 2) 2 3 q11EdgeS005G035082TAtanH3 q11EdgeS005G035082TAtanH2
    q11EdgeS005G035082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_011aaeb5bb791d71 : q11EdgeS005G035082TAtanH1 = N3.frac (2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanH1_exact : hsum (-q11EdgeS005G035082TAtanDown ^ 2) 1 5 = q11EdgeS005G035082TAtanH1 := by
  have hBridge1 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (-14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082TAtanH2 = N3.frac (1213770863410216754969652277698651379999308842342008072199773667865563962093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d57cfca32468c25
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-14867788981936841976601 : Int) * (1213770863410216754969652277698651379999308842342008072199773667865563962093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18046089069606388247177302975993178155723034104058942703138391294200719146105013716221799156985893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH2) = N3.frac (-18046089069606388247177302975993178155723034104058942703138391294200719146105013716221799156985893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18046089069606388247177302975993178155723034104058942703138391294200719146105013716221799156985893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH2)) = N3.frac (2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082TAtanH1 = N3.frac (2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_011aaeb5bb791d71
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH2)) = q11EdgeS005G035082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G035082TAtanDown ^ 2) 1 4 q11EdgeS005G035082TAtanH2 q11EdgeS005G035082TAtanH1
    q11EdgeS005G035082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_05ad97b5912f23f2 : q11EdgeS005G035082TAtanH0 = N3.frac (8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanH0_exact : hsum (-q11EdgeS005G035082TAtanDown ^ 2) 0 6 = q11EdgeS005G035082TAtanH0 := by
  have hBridge1 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (-14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G035082TAtanH1 = N3.frac (2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_011aaeb5bb791d71
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-14867788981936841976601 : Int) * (2449018937419044756919072767649839514210400689217875006585694665740463064130534821560299411254759387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36411496774313545958532152215094806898437015542681632940629180313437233033660419379896104079424108729194200016685739103587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH1) = N3.frac (-36411496774313545958532152215094806898437015542681632940629180313437233033660419379896104079424108729194200016685739103587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36411496774313545958532152215094806898437015542681632940629180313437233033660419379896104079424108729194200016685739103587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH1)) = N3.frac (8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G035082TAtanH0 = N3.frac (8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05ad97b5912f23f2
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G035082TAtanDown ^ 2)) * q11EdgeS005G035082TAtanH1)) = q11EdgeS005G035082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G035082TAtanDown ^ 2) 0 5 q11EdgeS005G035082TAtanH1 q11EdgeS005G035082TAtanH0
    q11EdgeS005G035082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G035082TAtanP0_exact : (q11EdgeS005G035082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G035082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G035082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G035082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_d72a235ea77b4250 : q11EdgeS005G035082TAtanP1 = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanP1_exact : (q11EdgeS005G035082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G035082TAtanP1 := by
  have hBridge1 : q11EdgeS005G035082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G035082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge9 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (14867788981936841976601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G035082TAtanP0 * (q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G035082TAtanP1 = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d72a235ea77b4250
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14867788981936841976601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14867788981936841976601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082TAtanP0 * (q11EdgeS005G035082TAtanDown ^ 2)) = q11EdgeS005G035082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082TAtanDown ^ 2) 0 q11EdgeS005G035082TAtanP0 q11EdgeS005G035082TAtanP1 q11EdgeS005G035082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_a9fa817b30419dbb : q11EdgeS005G035082TAtanP2 = N3.frac (221051149211402555995170888156283668631513201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanP2_exact : (q11EdgeS005G035082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G035082TAtanP2 := by
  have hBridge1 : q11EdgeS005G035082TAtanP1 = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d72a235ea77b4250
  have hBridge2 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge9 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (14867788981936841976601 : Int) * (14867788981936841976601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (221051149211402555995170888156283668631513201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G035082TAtanP1 * (q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (221051149211402555995170888156283668631513201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G035082TAtanP2 = N3.frac (221051149211402555995170888156283668631513201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9fa817b30419dbb
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (221051149211402555995170888156283668631513201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (221051149211402555995170888156283668631513201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082TAtanP1 * (q11EdgeS005G035082TAtanDown ^ 2)) = q11EdgeS005G035082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082TAtanDown ^ 2) 1 q11EdgeS005G035082TAtanP1 q11EdgeS005G035082TAtanP2 q11EdgeS005G035082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_1cb02b5f5ea33f5d : q11EdgeS005G035082TAtanP3 = N3.frac (3286541840689767757137370173107997211860972811903040708942464609801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanP3_exact : (q11EdgeS005G035082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G035082TAtanP3 := by
  have hBridge1 : q11EdgeS005G035082TAtanP2 = N3.frac (221051149211402555995170888156283668631513201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9fa817b30419dbb
  have hBridge2 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge9 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (221051149211402555995170888156283668631513201 : Int) * (14867788981936841976601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3286541840689767757137370173107997211860972811903040708942464609801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G035082TAtanP2 * (q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (3286541840689767757137370173107997211860972811903040708942464609801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G035082TAtanP3 = N3.frac (3286541840689767757137370173107997211860972811903040708942464609801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cb02b5f5ea33f5d
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3286541840689767757137370173107997211860972811903040708942464609801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3286541840689767757137370173107997211860972811903040708942464609801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082TAtanP2 * (q11EdgeS005G035082TAtanDown ^ 2)) = q11EdgeS005G035082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082TAtanDown ^ 2) 2 q11EdgeS005G035082TAtanP2 q11EdgeS005G035082TAtanP3 q11EdgeS005G035082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_b55ddd40eeee3b7e : q11EdgeS005G035082TAtanP4 = N3.frac (48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanP4_exact : (q11EdgeS005G035082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G035082TAtanP4 := by
  have hBridge1 : q11EdgeS005G035082TAtanP3 = N3.frac (3286541840689767757137370173107997211860972811903040708942464609801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1cb02b5f5ea33f5d
  have hBridge2 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge9 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3286541840689767757137370173107997211860972811903040708942464609801 : Int) * (14867788981936841976601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G035082TAtanP3 * (q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G035082TAtanP4 = N3.frac (48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b55ddd40eeee3b7e
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082TAtanP3 * (q11EdgeS005G035082TAtanDown ^ 2)) = q11EdgeS005G035082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082TAtanDown ^ 2) 3 q11EdgeS005G035082TAtanP3 q11EdgeS005G035082TAtanP4 q11EdgeS005G035082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_0da560de654ae13d : q11EdgeS005G035082TAtanP5 = N3.frac (726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanP5_exact : (q11EdgeS005G035082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G035082TAtanP5 := by
  have hBridge1 : q11EdgeS005G035082TAtanP4 = N3.frac (48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b55ddd40eeee3b7e
  have hBridge2 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge9 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (48863610567681756853229767237885355867942811720152845023523169126709599284211459037266401 : Int) * (14867788981936841976601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G035082TAtanP4 * (q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G035082TAtanP5 = N3.frac (726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0da560de654ae13d
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082TAtanP4 * (q11EdgeS005G035082TAtanDown ^ 2)) = q11EdgeS005G035082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082TAtanDown ^ 2) 4 q11EdgeS005G035082TAtanP4 q11EdgeS005G035082TAtanP5 q11EdgeS005G035082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_92e9e209f1d3f00e : q11EdgeS005G035082TAtanP6 = N3.frac (10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanP6_exact : (q11EdgeS005G035082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G035082TAtanP6 := by
  have hBridge1 : q11EdgeS005G035082TAtanP5 = N3.frac (726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0da560de654ae13d
  have hBridge2 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (121933543301 : Int) * (121933543301 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14867788981936841976601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G035082TAtanDown ^ 2) = (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanDown) := pow_two q11EdgeS005G035082TAtanDown
  have hBridge9 : (q11EdgeS005G035082TAtanDown ^ 2) = N3.frac (14867788981936841976601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (726493850815831460765259256381334752704615496193801962540076039937963445130310857964943583205454180632645483001 : Int) * (14867788981936841976601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G035082TAtanP5 * (q11EdgeS005G035082TAtanDown ^ 2)) = N3.frac (10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G035082TAtanP6 = N3.frac (10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92e9e209f1d3f00e
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G035082TAtanP5 * (q11EdgeS005G035082TAtanDown ^ 2)) = q11EdgeS005G035082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G035082TAtanDown ^ 2) 5 q11EdgeS005G035082TAtanP5 q11EdgeS005G035082TAtanP6 q11EdgeS005G035082TAtanP5_exact hBridge19
def q11EdgeS005G035082TAtanSeries : QI := ⟨((17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Rat) / (45045 * 2 ^ 520)), ((17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G035082TAtanShifted : QI := ⟨((17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Rat) / (45045 * 2 ^ 520)), ((17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G035082TAtanPositive : QI := ⟨((4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G035082TAtanValue : QI := ⟨((1605671486831 : Rat) / 1099511627776), ((802835743417 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_82e6453dd595cc66 : q11EdgeS005G035082TAtanSeries.lo = N3.frac (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_a9f7a264c4a08100 : q11EdgeS005G035082TAtanSeries.hi = N3.frac (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G035082TAtanSeries_exact : atser q11EdgeS005G035082TAtanRatio = q11EdgeS005G035082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G035082TAtanRatio q11EdgeS005G035082TAtanDown q11EdgeS005G035082TAtanUp q11EdgeS005G035082TAtanH0 q11EdgeS005G035082TAtanP6 q11EdgeS005G035082TAtanSeries
    q11EdgeS005G035082TAtanDown_exact q11EdgeS005G035082TAtanUp_exact q11EdgeS005G035082TAtanH0_exact q11EdgeS005G035082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G035082TAtanSeries.lo = N3.frac (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82e6453dd595cc66
      have hBridge3 : q11EdgeS005G035082TAtanSeries.hi = N3.frac (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9f7a264c4a08100
      have hBridge4 : q11EdgeS005G035082TAtanDown = N3.frac (121933543301) (1099511627776) := by simp only [q11EdgeS005G035082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G035082TAtanUp = N3.frac (60966771651) (549755813888) := by simp only [q11EdgeS005G035082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G035082TAtanH0 = N3.frac (8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_05ad97b5912f23f2
      have hBridge7 : q11EdgeS005G035082TAtanP6 = N3.frac (10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_92e9e209f1d3f00e
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (121933543301 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G035082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (121933543301 : Int) * (8911084330796824717199227778775341337653993556610577839017605490099906777254694320011825045036253477196210290868884325444253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1086560087108077234487919119807065131745888485090550887728484206328432309840448631774680619960964288476515923574762911810116999237099153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanH0) = N3.frac (1086560087108077234487919119807065131745888485090550887728484206328432309840448631774680619960964288476515923574762911810116999237099153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (121933543301 : Int) * (10801357270604486787905630961761269432154543294478501771299413140242966629021556174510208322862158236766079323109517098943351185259601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1317047764464823364197973655977644021530343686521173589944342191171704157120497923067044399002243559617030543352375073149209013093901231459482901 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanP6) = N3.frac (1317047764464823364197973655977644021530343686521173589944342191171704157120497923067044399002243559617030543352375073149209013093901231459482901) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (1317047764464823364197973655977644021530343686521173589944342191171704157120497923067044399002243559617030543352375073149209013093901231459482901 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1317047764464823364197973655977644021530343686521173589944342191171704157120497923067044399002243559617030543352375073149209013093901231459482901 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1317047764464823364197973655977644021530343686521173589944342191171704157120497923067044399002243559617030543352375073149209013093901231459482901) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((1086560087108077234487919119807065131745888485090550887728484206328432309840448631774680619960964288476515923574762911810116999237099153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1317047764464823364197973655977644021530343686521173589944342191171704157120497923067044399002243559617030543352375073149209013093901231459482901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanH0) - ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((1086560087108077234487919119807065131745888485090550887728484206328432309840448631774680619960964288476515923574762911810116999237099153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1317047764464823364197973655977644021530343686521173589944342191171704157120497923067044399002243559617030543352375073149209013093901231459482901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17076417070284340414247992091354564031145432611199186786802463514722090336874569354952022399872881650216377657766018634903376974393628893885292198797722703348029 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanH0) + ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (17076417070284340414247992091354564031145432611199186786802463514722090336874569354952022399872881650216377657766018634903376974393628893885292198797722703348029) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((60966771651 : Int) * 1099511627776 - (121933543301 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G035082TAtanUp - q11EdgeS005G035082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((17076417070284340414247992091354564031145432611199186786802463514722090336874569354952022399872881650216377657766018634903376974393628893885292198797722703348029 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanH0) + ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G035082TAtanUp - q11EdgeS005G035082TAtanDown)) = N3.frac (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanH0) - ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G035082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanH0) + ((q11EdgeS005G035082TAtanDown * q11EdgeS005G035082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G035082TAtanUp - q11EdgeS005G035082TAtanDown)) = q11EdgeS005G035082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_b7b6dd7f4c75f9a4 : q11EdgeS005G035082TAtanShifted.lo = N3.frac (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_2651a5035706d3e0 : q11EdgeS005G035082TAtanShifted.hi = N3.frac (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G035082TAtanShifted_exact : atanS q11EdgeS005G035082TAtanReduced = q11EdgeS005G035082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G035082TAtanReduced q11EdgeS005G035082TAtanRatio q11EdgeS005G035082TAtanIndex q11EdgeS005G035082TAtanSeries q11EdgeS005G035082TAtanShifted
    q11EdgeS005G035082TAtanIndex_exact q11EdgeS005G035082TAtanRatio_exact q11EdgeS005G035082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G035082TAtanShifted.lo = N3.frac (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7b6dd7f4c75f9a4
      have hBridge3 : q11EdgeS005G035082TAtanShifted.hi = N3.frac (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2651a5035706d3e0
      have hBridge4 : q11EdgeS005G035082TAtanSeries.lo = N3.frac (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82e6453dd595cc66
      have hBridge5 : q11EdgeS005G035082TAtanSeries.hi = N3.frac (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9f7a264c4a08100
      have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge10 : ((0 : Rat) + q11EdgeS005G035082TAtanSeries.lo) = N3.frac (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge15 : ((0 : Rat) + q11EdgeS005G035082TAtanSeries.hi) = N3.frac (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt18 : (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge19 : ((0 : Rat) + q11EdgeS005G035082TAtanSeries.lo) = q11EdgeS005G035082TAtanShifted.lo := by simpa only [hBridge10, hBridge2] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt21 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt22 : (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge23 : ((0 : Rat) + q11EdgeS005G035082TAtanSeries.hi) = q11EdgeS005G035082TAtanShifted.hi := by simpa only [hBridge15, hBridge3] using N3.eq hInt20 hInt21 hInt22
      simp only [q11QIFields082, q11EdgeS005G035082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge19, hBridge23⟩)
private theorem root158SharedFracBridge_ad42fa741e82cf4c : q11EdgeS005G035082TAtanPositive.lo = N3.frac (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_239e4d681e83de43 : q11EdgeS005G035082TAtanPositive.hi = N3.frac (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G035082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G035082TAtanPositive_exact : atanP q11EdgeS005G035082TAtanMagnitude = q11EdgeS005G035082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G035082TAtanMagnitude q11EdgeS005G035082TAtanReduced q11EdgeS005G035082TAtanShifted q11EdgeS005G035082TAtanPositive q11EdgeS005G035082TAtanReduced_exact q11EdgeS005G035082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G035082TAtanMagnitude = N3.frac (225432559) (25000000) := by simp only [q11EdgeS005G035082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082TAtanShifted.lo = N3.frac (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b7b6dd7f4c75f9a4
  have hBridge3 : q11EdgeS005G035082TAtanShifted.hi = N3.frac (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2651a5035706d3e0
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 25000000 < (225432559 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G035082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge15 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge9).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hBridge16 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : 0 < (2 : Int) := by decide +kernel
  have hInt19 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge20 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge16, hBridge15] using N3.le hInt17 hInt18 hInt19
  have hInt21 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge22 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt21
  have hBridge23 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge22, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge24 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge22, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge23).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17076417070424959577696975961417148078361465787441632390138807140212541062120894224927158742231200838628872653606913039015740735721954347949765739609344544325949 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082TAtanShifted.hi) = N3.frac (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (17076417070275213273240250865440672073709507538129981505054871781743776045489749445143177349266027032531292109897872613237945015136704875424551463263708486844099 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082TAtanShifted.lo) = N3.frac (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G035082TAtanPositive.lo = N3.frac (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad42fa741e82cf4c
  have hBridge46 : q11EdgeS005G035082TAtanPositive.hi = N3.frac (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_239e4d681e83de43
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G035082TAtanShifted.hi) = q11EdgeS005G035082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G035082TAtanShifted.lo) = q11EdgeS005G035082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G035082TAtanValue_exact : atanI q11LiteralS005G035082T = q11EdgeS005G035082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G035082T q11EdgeS005G035082TAtanMagnitude q11EdgeS005G035082TAtanPositive q11EdgeS005G035082TAtanValue q11EdgeS005G035082TAtanMagnitude_exact q11EdgeS005G035082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G035082T = N3.frac (225432559) (25000000) := by simp only [q11LiteralS005G035082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G035082TAtanPositive.lo = N3.frac (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad42fa741e82cf4c
  have hBridge3 : q11EdgeS005G035082TAtanPositive.hi = N3.frac (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_239e4d681e83de43
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (25000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 25000000 ≤ (225432559 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G035082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt10 : (1605671486831 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2844578046762936018177592369396968217483306873494703616229864575870427767864367556681865801760448758970131829255055173970321128139822379520752628101691357120112748749737951232 rfl
  have hInt11 : (4306567788165988554205634680898832940013330528937782398862811761274683398981912288206673758696029090043946528270117474064393317462484094024395498436987626884003437651263186807 : Int) * 1099511627776 < ((1605671486831 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104419551890698192517290228475015858748665945785493452615632617647379169316603749812472224415958296207101984475463694001882698282365771080991042403577481279887251250262048767 rfl
  have hBridge12 : (rdn q11EdgeS005G035082TAtanPositive.lo) = N3.frac (1605671486831) 1099511627776 := root129_rdn_cert (1605671486831 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt14 : ((1605671486834 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 86990484508252831576275719827692095920838231112602062886531889457082047101804311597965216940861989064660764627030941752840391013421086542878037652231677625878453218101428223 rfl
  have hInt15 : (4306567788168844738311122258765920004588151191494396402592893121923909644805707202377540026371534582221284790661074895879315202026918576802008559888313122566399248594121562249 : Int) * 1099511627776 ≤ (1605671486834 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2862007114145381379118606878044291980311134588167595005958965304060724890079166994896372809235545066112573049103487926219363435408767064058865632853037160774121546781898571776 rfl
  have hBridge16 : (rup q11EdgeS005G035082TAtanPositive.hi) = N3.frac (1605671486834) 1099511627776 := root129_rup_cert (1605671486834 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G035082TAtanValue.lo = N3.frac (1605671486831) (1099511627776) := by simp only [q11EdgeS005G035082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G035082TAtanValue.hi = N3.frac (802835743417) (549755813888) := by simp only [q11EdgeS005G035082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1605671486831 : Int) * 1099511627776 = (1605671486831 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G035082TAtanPositive.lo) = q11EdgeS005G035082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1605671486834 : Int) * 549755813888 = (802835743417 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G035082TAtanPositive.hi) = q11EdgeS005G035082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G035082T : QI := ⟨((1605671486831 : Rat) / 549755813888), ((802835743417 : Rat) / 274877906944)⟩
theorem q11EdgeS005G035082T_exact : smul 2 (atanI q11LiteralS005G035082T) = q11EdgeS005G035082T := by
  exact q11TFromAtan082_exact q11LiteralS005G035082T q11EdgeS005G035082TAtanValue q11EdgeS005G035082T q11EdgeS005G035082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G035082TAtanValue.lo = N3.frac (1605671486831) (1099511627776) := by simp only [q11EdgeS005G035082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G035082TAtanValue.hi = N3.frac (802835743417) (549755813888) := by simp only [q11EdgeS005G035082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G035082T.lo = N3.frac (1605671486831) (549755813888) := by simp only [q11EdgeS005G035082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G035082T.hi = N3.frac (802835743417) (274877906944) := by simp only [q11EdgeS005G035082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1605671486831 : Int) * (549755813888 : Int) = (1605671486831 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G035082TAtanValue.lo) = N3.frac (1605671486831) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1605671486831 : Int) * 549755813888 = (1605671486831 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G035082TAtanValue.lo) = q11EdgeS005G035082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (802835743417 : Int) * (274877906944 : Int) = (802835743417 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G035082TAtanValue.hi) = N3.frac (802835743417) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (802835743417 : Int) * 274877906944 = (802835743417 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G035082TAtanValue.hi) = q11EdgeS005G035082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
