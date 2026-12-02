/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G007.Edges08_08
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

def q11EdgeS005G007082PE : List EV := [q11EdgeS005G007082P00, q11EdgeS005G007082P01, q11EdgeS005G007082P02, q11EdgeS005G007082P03, q11EdgeS005G007082P04, q11EdgeS005G007082P05, q11EdgeS005G007082P06, q11EdgeS005G007082P07, q11EdgeS005G007082P08]
def q11EdgeS005G007082FE : List EV := [q11EdgeS005G007082F00, q11EdgeS005G007082F01, q11EdgeS005G007082F02, q11EdgeS005G007082F03, q11EdgeS005G007082F04]
theorem q11EdgeS005G007082PE_exact : q11PEdges q11EdgeS005G007082X q11EdgeS005G007082Y = q11EdgeS005G007082PE := by
  change [edge (q11EdgeS005G007082X - pinnedEdge 0) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X - pinnedEdge 1) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X - pinnedEdge 2) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X - pinnedEdge 3) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X - pinnedEdge 4) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X - pinnedEdge 5) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X - pinnedEdge 6) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X - pinnedEdge 7) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X - pinnedEdge 8) q11EdgeS005G007082Y] = q11EdgeS005G007082PE
  rw [q11EdgeS005G007082P00_exact, q11EdgeS005G007082P01_exact, q11EdgeS005G007082P02_exact, q11EdgeS005G007082P03_exact, q11EdgeS005G007082P04_exact, q11EdgeS005G007082P05_exact, q11EdgeS005G007082P06_exact, q11EdgeS005G007082P07_exact, q11EdgeS005G007082P08_exact]
  rfl
theorem q11EdgeS005G007082FE_exact : q11FEdges q11EdgeS005G007082X q11EdgeS005G007082Y = q11EdgeS005G007082FE := by
  change [edge (q11EdgeS005G007082X + frequencyEdge 0) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X + frequencyEdge 1) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X + frequencyEdge 2) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X + frequencyEdge 3) q11EdgeS005G007082Y, edge (q11EdgeS005G007082X + frequencyEdge 4) q11EdgeS005G007082Y] = q11EdgeS005G007082FE
  rw [q11EdgeS005G007082F00_exact, q11EdgeS005G007082F01_exact, q11EdgeS005G007082F02_exact, q11EdgeS005G007082F03_exact, q11EdgeS005G007082F04_exact]
  rfl
def q11EdgeS005G007082W : QI := ⟨((-91685908275589806028671453198965662281875320481 : Rat) / 19171135515310203863040000000000000000000000000), ((-2506081491234659009281169649870773336344370571141 : Rat) / 524011037418478905589760000000000000000000000000)⟩
def q11EdgeS005G007082D : QI := ⟨((79594119913440520316846000322589444231953551 : Rat) / 26829365115826119966195712000000000000000000), ((79594120259404725373253776381695967713160079 : Rat) / 26829365115826119966195712000000000000000000)⟩
theorem q11EdgeS005G007082WCore_exact : q11WIcore q11EdgeS005G007082X q11EdgeS005G007082PE q11EdgeS005G007082FE q11EdgeS005G007082E0 q11EdgeS005G007082E2 q11LiteralS005G007082FS48 = q11EdgeS005G007082W := by
  exact q11WICore082_exact q11EdgeS005G007082X q11EdgeS005G007082PE q11EdgeS005G007082FE q11EdgeS005G007082E0 q11EdgeS005G007082E2 q11LiteralS005G007082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G007082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G007082X = (Li2Lean.P0.Q11Data.N3.frac (4526791192511800441) (3904186467964045000)) := by unfold q11EdgeS005G007082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G007082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (112402248379) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (112402248381) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G007082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (88108586127) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (88108586129) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G007082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (134612364523) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (134612364527) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G007082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (99480296811) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (99480296815) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G007082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (70080458085) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (70080458107) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G007082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (45419263077) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (45419263211) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G007082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24253007805) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (24253008091) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G007082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5126325205) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5126325209) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G007082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13551446787) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-6775723391) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G007082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (167900639339) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (671602557361) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G007082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1649936513317) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1649936513323) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G007082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1489750174259) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2979500348527) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G007082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4584743605279) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2292371802951) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G007082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1603446129529) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (6413784518125) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G007082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (86007478441) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (344029913791) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G007082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-197120392381) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-197120392377) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G007082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4310276255) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (-137928840073) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G007082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((112402248379 : Int) * (549755813888) - (-6775723391) * (549755813888)) * (274877906944) = (59588985885) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (112402248379) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-6775723391) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (59588985885) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((112402248381 : Int) * (1099511627776) - (-13551446787) * (549755813888)) * (1099511627776) = (238355943549) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (112402248381) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-13551446787) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (238355943549) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (59588985885) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (238355943549) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((86007478441 : Int) * (1099511627776) - (-197120392377) * (274877906944)) * (1099511627776) = (541150306141) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (86007478441) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-197120392377) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (541150306141) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((344029913791 : Int) * (1099511627776) - (-197120392381) * (1099511627776)) * (274877906944) = (135287576543) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (344029913791) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-197120392381) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (135287576543) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082E0.g q11EdgeS005G007082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (541150306141) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (135287576543) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((59588985885 : Int) * (1099511627776) + (541150306141) * (274877906944)) * (1099511627776) = (779506249681) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (59588985885) (274877906944)) + (Li2Lean.P0.Q11Data.N3.frac (541150306141) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (779506249681) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((238355943549 : Int) * (274877906944) + (135287576543) * (1099511627776)) * (1099511627776) = (779506249721) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (238355943549) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (135287576543) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (779506249721) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082E0.g q11EdgeS005G007082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (779506249681) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (779506249721) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (2046918114915933224960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((4526791192511800441 : Int) * (1257187716482548928405104471)) * (2046918114915933224960000000000000000000000000) = (5691026282307224938528817037524429326908871711) * (3904186467964045000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (4526791192511800441) (3904186467964045000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5691026282307224938528817037524429326908871711) (2046918114915933224960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (3904186467964045000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (6240604008890040320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((4526791192511800441 : Int) * (157148464642155793327314923)) * (6240604008890040320000000000000000000000000) = (17350689894118608064199751430784947583836123) * (3904186467964045000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (4526791192511800441) (3904186467964045000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17350689894118608064199751430784947583836123) (6240604008890040320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (3904186467964045000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (3904186467964045000) ≤ (4526791192511800441) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4526791192511800441) (3904186467964045000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5691026282307224938528817037524429326908871711) (2046918114915933224960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17350689894118608064199751430784947583836123) (6240604008890040320000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((167900639339 : Int) * (1099511627776) - (344029913791) * (274877906944)) * (1099511627776) = (327572643565) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (167900639339) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (344029913791) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (327572643565) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((671602557361 : Int) * (274877906944) - (86007478441) * (1099511627776)) * (1099511627776) = (327572643597) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (671602557361) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (86007478441) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (327572643597) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (327572643565) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (327572643597) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (2046918114915933224960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (2046918114915933224960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((5691026282307224938528817037524429326908871711 : Int) * (1099511627776) + (327572643565) * (2046918114915933224960000000000000000000000000)) * (2046918114915933224960000000000000000000000000) = (6300855556619092845109084192694870000736996711) * (2046918114915933224960000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (5691026282307224938528817037524429326908871711) (2046918114915933224960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (327572643565) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (6300855556619092845109084192694870000736996711) (2046918114915933224960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (6240604008890040320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (1560151002222510080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((17350689894118608064199751430784947583836123 : Int) * (1099511627776) + (327572643597) * (6240604008890040320000000000000000000000000)) * (1560151002222510080000000000000000000000000) = (4802481371678616241930728583046616839806687) * (6240604008890040320000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (17350689894118608064199751430784947583836123) (6240604008890040320000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (327572643597) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4802481371678616241930728583046616839806687) (1560151002222510080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6300855556619092845109084192694870000736996711) (2046918114915933224960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (4802481371678616241930728583046616839806687) (1560151002222510080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (2046918114915933224960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (2046918114915933224960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((6300855556619092845109084192694870000736996711 : Int) * (2000000000000000000000) + (1693147180559945309417) * (2046918114915933224960000000000000000000000000)) * (2046918114915933224960000000000000000000000000) = (8033722374172588082167681295391638934461156711) * (2046918114915933224960000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (6300855556619092845109084192694870000736996711) (2046918114915933224960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8033722374172588082167681295391638934461156711) (2046918114915933224960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (1560151002222510080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (1560151002222510080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((4802481371678616241930728583046616839806687 : Int) * (1000000000000000000000) + (846573590279972654709) * (1560151002222510080000000000000000000000000)) * (1560151002222510080000000000000000000000000) = (6123264007009024197006658889261728806526687) * (1560151002222510080000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (4802481371678616241930728583046616839806687) (1560151002222510080000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6123264007009024197006658889261728806526687) (1560151002222510080000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8033722374172588082167681295391638934461156711) (2046918114915933224960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (6123264007009024197006658889261728806526687) (1560151002222510080000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((112402248379 : Int) * (549755813888) - (88108586129) * (549755813888)) * (274877906944) = (12146831125) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (112402248379) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (88108586129) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (12146831125) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((112402248381 : Int) * (549755813888) - (88108586127) * (549755813888)) * (274877906944) = (12146831127) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (112402248381) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (88108586127) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (12146831127) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12146831125) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (12146831127) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (12146831125)) * (206158430208000000000) = (680222543) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12146831125) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (12146831127)) * (8589934592000000000000) = (28342605963) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12146831127) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)), (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0218 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0219 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((88108586127 : Int) * (1099511627776) - (134612364527) * (549755813888)) * (1099511627776) = (41604807727) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (88108586127) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (134612364527) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (41604807727) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((88108586129 : Int) * (1099511627776) - (134612364523) * (549755813888)) * (1099511627776) = (41604807735) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (88108586129) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (134612364523) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (41604807735) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (41604807727) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (41604807735) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (41604807727)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41604807727) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (41604807735)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (41604807735) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0272 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((134612364523 : Int) * (1099511627776) - (99480296815) * (1099511627776)) * (274877906944) = (8783016927) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (134612364523) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (99480296815) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (8783016927) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((134612364527 : Int) * (1099511627776) - (99480296811) * (1099511627776)) * (274877906944) = (8783016929) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (134612364527) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (99480296811) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (8783016929) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8783016927) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (8783016929) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (8783016927)) * (1374389534720000000000) = (12612723381137848177) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (8783016927) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (12612723381137848177) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (8783016929)) * (4123168604160000000000) = (37838170152029757037) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (8783016929) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (37838170152029757037) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12612723381137848177) (1374389534720000000000)), (Li2Lean.P0.Q11Data.N3.frac (37838170152029757037) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((99480296811 : Int) * (1099511627776) - (70080458107) * (1099511627776)) * (68719476736) = (1837489919) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (99480296811) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (70080458107) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1837489919) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((99480296815 : Int) * (1099511627776) - (70080458085) * (1099511627776)) * (549755813888) = (14699919365) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (99480296815) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (70080458085) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (14699919365) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1837489919) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (14699919365) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (1837489919)) * (25769803776000000000000) = (380248573543622313151) * (375000000000) * (68719476736) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1837489919) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (380248573543622313151) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (14699919365)) * (41231686041600000000000) = (608397718207837450817) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (14699919365) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (608397718207837450817) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (380248573543622313151) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (608397718207837450817) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((70080458085 : Int) * (1099511627776) - (45419263211) * (1099511627776)) * (549755813888) = (12330597437) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (70080458085) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (45419263211) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12330597437) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((70080458107 : Int) * (1099511627776) - (45419263077) * (1099511627776)) * (549755813888) = (12330597515) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (70080458107) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (45419263077) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12330597515) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12330597437) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (12330597515) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (12330597437)) * (4123168604160000000000) = (64329760589126325769) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (12330597437) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (64329760589126325769) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (12330597515)) * (824633720832000000000) = (12865952199211773011) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (12330597515) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (12865952199211773011) (824633720832000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (64329760589126325769) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (12865952199211773011) (824633720832000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((45419263077 : Int) * (1099511627776) - (24253008091) * (1099511627776)) * (549755813888) = (10583127493) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (45419263077) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24253008091) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10583127493) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((45419263211 : Int) * (1099511627776) - (24253007805) * (1099511627776)) * (549755813888) = (10583127703) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (45419263211) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (24253007805) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10583127703) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10583127493) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (10583127703) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10583127493)) * (51539607552000000000000) = (851039038614115291783) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10583127493) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (851039038614115291783) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (10583127703)) * (51539607552000000000000) = (851039055501202613293) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10583127703) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (851039055501202613293) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (851039038614115291783) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (851039055501202613293) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0480 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((24253007805 : Int) * (1099511627776) - (5126325209) * (1099511627776)) * (274877906944) = (4781670649) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (24253007805) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5126325209) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4781670649) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((24253008091 : Int) * (1099511627776) - (5126325205) * (1099511627776)) * (549755813888) = (9563341443) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (24253008091) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5126325205) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9563341443) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4781670649) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (9563341443) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (4781670649)) * (25769803776000000000000) = (448281623338968329351) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4781670649) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (448281623338968329351) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (9563341443)) * (17179869184000000000000) = (298854420090562219519) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9563341443) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (298854420090562219519) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (448281623338968329351) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (298854420090562219519) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((5126325205 : Int) * (549755813888) - (-6775723391) * (1099511627776)) * (1099511627776) = (18677771987) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (5126325205) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-6775723391) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (18677771987) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((5126325209 : Int) * (1099511627776) - (-13551446787) * (1099511627776)) * (274877906944) = (4669442999) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (5126325209) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-13551446787) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4669442999) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18677771987) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4669442999) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (18677771987)) * (103079215104000000000000) = (1751041123762572228013) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18677771987) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1751041123762572228013) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (4669442999)) * (25769803776000000000000) = (437760281151580557001) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4669442999) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (437760281151580557001) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1751041123762572228013) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (437760281151580557001) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((1649936513317 : Int) * (1099511627776) - (671602557361) * (1099511627776)) * (274877906944) = (244583488989) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1649936513317) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (671602557361) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (244583488989) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((1649936513323 : Int) * (274877906944) - (167900639339) * (1099511627776)) * (1099511627776) = (978333955967) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (1649936513323) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (167900639339) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (978333955967) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (244583488989) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (978333955967) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (244583488989)) * (17179869184000000000000) = (11895655576683333083433) * (187500000000) * (274877906944) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (244583488989) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (11895655576683333083433) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (978333955967)) * (206158430208000000000000) = (142747866921804997549897) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (978333955967) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (142747866921804997549897) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11895655576683333083433) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (142747866921804997549897) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((1489750174259 : Int) * (1099511627776) - (1649936513323) * (549755813888)) * (1099511627776) = (1329563835195) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1489750174259) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1649936513323) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1329563835195) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((2979500348527 : Int) * (1099511627776) - (1649936513317) * (1099511627776)) * (549755813888) = (664781917605) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (2979500348527) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1649936513317) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (664781917605) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1329563835195) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (664781917605) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (21990232555520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (1329563835195)) * (21990232555520000000000) = (5779868167058804487553) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1329563835195) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5779868167058804487553) (21990232555520000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (10995116277760000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (664781917605)) * (10995116277760000000000) = (2889934083562006177567) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (664781917605) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2889934083562006177567) (10995116277760000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5779868167058804487553) (21990232555520000000000)), (Li2Lean.P0.Q11Data.N3.frac (2889934083562006177567) (10995116277760000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0664 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((4584743605279 : Int) * (1099511627776) - (2979500348527) * (1099511627776)) * (68719476736) = (100327703547) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (4584743605279) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2979500348527) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (100327703547) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((2292371802951 : Int) * (549755813888) - (1489750174259) * (549755813888)) * (137438953472) = (200655407173) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (2292371802951) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1489750174259) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (200655407173) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F03.g q11EdgeS005G007082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (100327703547) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (200655407173) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (100327703547)) * (34359738368000000000000) = (223648368630511755183) * (500000000000) * (68719476736) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (100327703547) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (223648368630511755183) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (200655407173)) * (68719476736000000000000) = (447296737437128618897) * (500000000000) * (137438953472) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (200655407173) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (447296737437128618897) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F03.g q11EdgeS005G007082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (223648368630511755183) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (447296737437128618897) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((1603446129529 : Int) * (549755813888) - (2292371802951) * (274877906944)) * (549755813888) = (914520456107) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (1603446129529) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (2292371802951) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (914520456107) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((6413784518125 : Int) * (1099511627776) - (4584743605279) * (1099511627776)) * (549755813888) = (914520456423) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (6413784518125) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4584743605279) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (914520456423) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F04.g q11EdgeS005G007082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (914520456107) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (914520456423) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (914520456107)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (914520456107) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (914520456423)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (914520456423) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F04.g q11EdgeS005G007082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (1560151002222510080000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (6240604008890040320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((779506249681 : Int) * (1560151002222510080000000000000000000000000) - (6123264007009024197006658889261728806526687) * (1099511627776)) * (6240604008890040320000000000000000000000000) = (-20068737354341145472547008603445078067903623) * (1099511627776) * (1560151002222510080000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (779506249681) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (6123264007009024197006658889261728806526687) (1560151002222510080000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-20068737354341145472547008603445078067903623) (6240604008890040320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (2046918114915933224960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (2046918114915933224960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((779506249721 : Int) * (2046918114915933224960000000000000000000000000) - (8033722374172588082167681295391638934461156711) * (1099511627776)) * (2046918114915933224960000000000000000000000000) = (-6582545849126177603471200808998664080945531711) * (1099511627776) * (2046918114915933224960000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (779506249721) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (8033722374172588082167681295391638934461156711) (2046918114915933224960000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6582545849126177603471200808998664080945531711) (2046918114915933224960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082E0.g q11EdgeS005G007082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-20068737354341145472547008603445078067903623) (6240604008890040320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6582545849126177603471200808998664080945531711) (2046918114915933224960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (206158430208000000000) + (680222543) * (1)) * (206158430208000000000) = (680222543) * (1) * (206158430208000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)) = (Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (8589934592000000000000) + (28342605963) * (1)) * (8589934592000000000000) = (28342605963) * (1) * (8589934592000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)), (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((680222543 : Int) * (1) + (0) * (206158430208000000000)) * (206158430208000000000) = (680222543) * (206158430208000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((28342605963 : Int) * (1) + (0) * (8589934592000000000000)) * (8589934592000000000000) = (28342605963) * (8589934592000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)), (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (206158430208000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((680222543 : Int) * (1374389534720000000000) + (12612723381137848177) * (206158430208000000000)) * (4123168604160000000000) = (37838170157017995391) * (206158430208000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (680222543) (206158430208000000000)) + (Li2Lean.P0.Q11Data.N3.frac (12612723381137848177) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (37838170157017995391) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((28342605963 : Int) * (4123168604160000000000) + (37838170152029757037) * (8589934592000000000000)) * (103079215104000000000000) = (945954254140855197481) * (8589934592000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (28342605963) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (37838170152029757037) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (945954254140855197481) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37838170157017995391) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (945954254140855197481) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((37838170157017995391 : Int) * (25769803776000000000000) + (380248573543622313151) * (4123168604160000000000)) * (103079215104000000000000) = (2466948548099939137379) * (4123168604160000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (37838170157017995391) (4123168604160000000000)) + (Li2Lean.P0.Q11Data.N3.frac (380248573543622313151) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2466948548099939137379) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((945954254140855197481 : Int) * (41231686041600000000000) + (608397718207837450817) * (103079215104000000000000)) * (68719476736000000000000) = (1644632366440299216349) * (103079215104000000000000) * (41231686041600000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (945954254140855197481) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (608397718207837450817) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1644632366440299216349) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2466948548099939137379) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1644632366440299216349) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((2466948548099939137379 : Int) * (4123168604160000000000) + (64329760589126325769) * (103079215104000000000000)) * (8589934592000000000000) = (339599380235674773467) * (103079215104000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (2466948548099939137379) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (64329760589126325769) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (339599380235674773467) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (824633720832000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((1644632366440299216349 : Int) * (824633720832000000000) + (12865952199211773011) * (68719476736000000000000)) * (206158430208000000000000) = (8150385149123840901797) * (68719476736000000000000) * (824633720832000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (1644632366440299216349) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (12865952199211773011) (824633720832000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8150385149123840901797) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (339599380235674773467) (8589934592000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8150385149123840901797) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((339599380235674773467 : Int) * (51539607552000000000000) + (851039038614115291783) * (8589934592000000000000)) * (10307921510400000000000) = (577727064005632786517) * (8589934592000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (339599380235674773467) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (851039038614115291783) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (577727064005632786517) (10307921510400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((8150385149123840901797 : Int) * (51539607552000000000000) + (851039055501202613293) * (206158430208000000000000)) * (68719476736000000000000) = (3851513790376217118323) * (206158430208000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (8150385149123840901797) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (851039055501202613293) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3851513790376217118323) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (577727064005632786517) (10307921510400000000000)), (Li2Lean.P0.Q11Data.N3.frac (3851513790376217118323) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (10307921510400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((577727064005632786517 : Int) * (25769803776000000000000) + (448281623338968329351) * (10307921510400000000000)) * (51539607552000000000000) = (3785198566706100591287) * (10307921510400000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (577727064005632786517) (10307921510400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (448281623338968329351) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3785198566706100591287) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((3851513790376217118323 : Int) * (17179869184000000000000) + (298854420090562219519) * (68719476736000000000000)) * (68719476736000000000000) = (5046931470738465996399) * (68719476736000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (3851513790376217118323) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (298854420090562219519) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5046931470738465996399) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3785198566706100591287) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5046931470738465996399) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((3785198566706100591287 : Int) * (103079215104000000000000) + (1751041123762572228013) * (51539607552000000000000)) * (103079215104000000000000) = (9321438257174773410587) * (51539607552000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (3785198566706100591287) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1751041123762572228013) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9321438257174773410587) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((5046931470738465996399 : Int) * (25769803776000000000000) + (437760281151580557001) * (68719476736000000000000)) * (41231686041600000000000) = (3728575332285608489041) * (68719476736000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (5046931470738465996399) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (437760281151580557001) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3728575332285608489041) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9321438257174773410587) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3728575332285608489041) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (9321438257174773410587)) * (51539607552000000000000) = (9321438257174773410587) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (9321438257174773410587) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9321438257174773410587) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (3728575332285608489041)) * (20615843020800000000000) = (3728575332285608489041) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (3728575332285608489041) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3728575332285608489041) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9321438257174773410587) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3728575332285608489041) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (6240604008890040320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (2396391939413775482880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-20068737354341145472547008603445078067903623 : Int) * (20615843020800000000000) - (3728575332285608489041) * (6240604008890040320000000000000000000000000)) * (2396391939413775482880000000000000000000000000) = (-8139805888549839015897464813749483519334756857) * (6240604008890040320000000000000000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-20068737354341145472547008603445078067903623) (6240604008890040320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (3728575332285608489041) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-8139805888549839015897464813749483519334756857) (2396391939413775482880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (2046918114915933224960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (49126034757982397399040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-6582545849126177603471200808998664080945531711 : Int) * (51539607552000000000000) - (9321438257174773410587) * (2046918114915933224960000000000000000000000000)) * (49126034757982397399040000000000000000000000000) = (-166866020570831021747967817062144291559636120439) * (2046918114915933224960000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-6582545849126177603471200808998664080945531711) (2046918114915933224960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (9321438257174773410587) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-166866020570831021747967817062144291559636120439) (49126034757982397399040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082E0.g q11EdgeS005G007082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8139805888549839015897464813749483519334756857) (2396391939413775482880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-166866020570831021747967817062144291559636120439) (49126034757982397399040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (17179869184000000000000) + (11895655576683333083433) * (1)) * (17179869184000000000000) = (11895655576683333083433) * (1) * (17179869184000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (11895655576683333083433) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11895655576683333083433) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (142747866921804997549897) * (1)) * (206158430208000000000000) = (142747866921804997549897) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (142747866921804997549897) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (142747866921804997549897) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11895655576683333083433) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (142747866921804997549897) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (21990232555520000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((11895655576683333083433 : Int) * (21990232555520000000000) + (5779868167058804487553) * (17179869184000000000000)) * (549755813888000000000000) = (525157682630336770858681) * (17179869184000000000000) * (21990232555520000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (11895655576683333083433) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (5779868167058804487553) (21990232555520000000000)) = (Li2Lean.P0.Q11Data.N3.frac (525157682630336770858681) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (10995116277760000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((142747866921804997549897 : Int) * (10995116277760000000000) + (2889934083562006177567) * (206158430208000000000000)) * (824633720832000000000000) = (787736523954370453517113) * (206158430208000000000000) * (10995116277760000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (142747866921804997549897) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2889934083562006177567) (10995116277760000000000)) = (Li2Lean.P0.Q11Data.N3.frac (787736523954370453517113) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (525157682630336770858681) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (787736523954370453517113) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((525157682630336770858681 : Int) * (34359738368000000000000) + (223648368630511755183) * (549755813888000000000000)) * (549755813888000000000000) = (528736056528424958941609) * (549755813888000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (525157682630336770858681) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (223648368630511755183) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (528736056528424958941609) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((787736523954370453517113 : Int) * (68719476736000000000000) + (447296737437128618897) * (824633720832000000000000)) * (824633720832000000000000) = (793104084803615996943877) * (824633720832000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (787736523954370453517113) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (447296737437128618897) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (793104084803615996943877) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F03.g q11EdgeS005G007082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (528736056528424958941609) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (793104084803615996943877) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((528736056528424958941609 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (528736056528424958941609) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (528736056528424958941609) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (528736056528424958941609) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((793104084803615996943877 : Int) * (1) + (0) * (824633720832000000000000)) * (824633720832000000000000) = (793104084803615996943877) * (824633720832000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (793104084803615996943877) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (793104084803615996943877) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F03.g q11EdgeS005G007082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F04.g q11EdgeS005G007082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (528736056528424958941609) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (793104084803615996943877) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (2396391939413775482880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (19171135515310203863040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-8139805888549839015897464813749483519334756857 : Int) * (824633720832000000000000) - (793104084803615996943877) * (2396391939413775482880000000000000000000000000)) * (19171135515310203863040000000000000000000000000) = (-83556579704014220150280780376935171832656570481) * (2396391939413775482880000000000000000000000000) * (824633720832000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-8139805888549839015897464813749483519334756857) (2396391939413775482880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (793104084803615996943877) (824633720832000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-83556579704014220150280780376935171832656570481) (19171135515310203863040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (49126034757982397399040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (1572033112255436716769280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-166866020570831021747967817062144291559636120439 : Int) * (549755813888000000000000) - (528736056528424958941609) * (49126034757982397399040000000000000000000000000)) * (1572033112255436716769280000000000000000000000000) = (-6851639531086135477043958871976117170048736713423) * (49126034757982397399040000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-166866020570831021747967817062144291559636120439) (49126034757982397399040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (528736056528424958941609) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6851639531086135477043958871976117170048736713423) (1572033112255436716769280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082E0.g q11EdgeS005G007082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F03.g q11EdgeS005G007082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F04.g q11EdgeS005G007082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-83556579704014220150280780376935171832656570481) (19171135515310203863040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6851639531086135477043958871976117170048736713423) (1572033112255436716769280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-137928840073) * (51539607552000000000000)) * (51539607552000000000000) = (10927427948847333314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-137928840073) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10927427948847333314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (34359738368) - (-4310276255) * (103079215104000000000000)) * (103079215104000000000000) = (21854855905935469454039) * (103079215104000000000000) * (34359738368) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-4310276255) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (21854855905935469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G007082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10927427948847333314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (21854855905935469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (10927427948847333314171)) * (25769803776000000000000) = (10927427948847333314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (10927427948847333314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10927427948847333314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (21854855905935469454039)) * (51539607552000000000000) = (21854855905935469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (21854855905935469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (21854855905935469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G007082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10927427948847333314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (21854855905935469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (19171135515310203863040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (19171135515310203863040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-83556579704014220150280780376935171832656570481 : Int) * (51539607552000000000000) - (21854855905935469454039) * (19171135515310203863040000000000000000000000000)) * (19171135515310203863040000000000000000000000000) = (-91685908275589806028671453198965662281875320481) * (19171135515310203863040000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-83556579704014220150280780376935171832656570481) (19171135515310203863040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (21854855905935469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-91685908275589806028671453198965662281875320481) (19171135515310203863040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (1572033112255436716769280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (524011037418478905589760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-6851639531086135477043958871976117170048736713423 : Int) * (25769803776000000000000) - (10927427948847333314171) * (1572033112255436716769280000000000000000000000000)) * (524011037418478905589760000000000000000000000000) = (-2506081491234659009281169649870773336344370571141) * (1572033112255436716769280000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-6851639531086135477043958871976117170048736713423) (1572033112255436716769280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (10927427948847333314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2506081491234659009281169649870773336344370571141) (524011037418478905589760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082E0.g q11EdgeS005G007082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F03.g q11EdgeS005G007082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F04.g q11EdgeS005G007082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G007082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-91685908275589806028671453198965662281875320481) (19171135515310203863040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2506081491234659009281169649870773336344370571141) (524011037418478905589760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G007082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-91685908275589806028671453198965662281875320481) (19171135515310203863040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-2506081491234659009281169649870773336344370571141) (524011037418478905589760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G007082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082E0.g q11EdgeS005G007082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F03.g q11EdgeS005G007082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F04.g q11EdgeS005G007082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G007082FS48.v))) q11EdgeS005G007082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082E0.g q11EdgeS005G007082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G007082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F00.g q11EdgeS005G007082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P00.g q11EdgeS005G007082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P01.g q11EdgeS005G007082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P02.g q11EdgeS005G007082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P03.g q11EdgeS005G007082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P04.g q11EdgeS005G007082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P05.g q11EdgeS005G007082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P06.g q11EdgeS005G007082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082P07.g q11EdgeS005G007082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F01.g q11EdgeS005G007082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F02.g q11EdgeS005G007082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F03.g q11EdgeS005G007082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G007082F04.g q11EdgeS005G007082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G007082FS48.v))) = q11EdgeS005G007082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G007082DCore_exact : q11DIcore q11EdgeS005G007082Xp q11EdgeS005G007082Yp q11EdgeS005G007082PE q11EdgeS005G007082FE q11EdgeS005G007082E0 q11EdgeS005G007082E2 q11LiteralS005G007082FS48 = q11EdgeS005G007082D := by
  refine q11DICore082_exact q11EdgeS005G007082Xp q11EdgeS005G007082Yp q11EdgeS005G007082PE q11EdgeS005G007082FE q11EdgeS005G007082E0 q11EdgeS005G007082E2 q11LiteralS005G007082FS48 q11EdgeGlobals082L11 q11EdgeS005G007082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G007082Xp = N3.frac (-997843689996000) (780837293592809) := by simp only [q11EdgeS005G007082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G007082Yp = N3.frac (4388259767246739) (156167458718561800) := by simp only [q11EdgeS005G007082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G007082FS48.c0 = N3.frac (2665299048968410852671974564684988996506480862957542489172836056857465700006707944920930761558875030567429774073993869051556094935640494358102815738348582434324602575703307173706557792988980113216124233807344209653478454395525375831171038000253786052877410764547033063901778662454085164282362401126111427492860263087606220242440475331727298222515121549199902714513077634802949244808547074317622881559879441490684380280630040093166023219685057579973917432133952793206019895631910306961885696864490022958446413953341929475502587279806879172284631956747988187279484040556397208841398993342529605037364011387168287300299230688785499144041121428667932845745194573421376563490580448433408075154684427589152696494371009921) (6964761999486906716714173557536088367592541634764076467312772952861060358468222830863533705011834375262571646237101397666159110129817564969220726715628291020305682452571191251374150268421850875153762329245537253271817701888539287125154207969126029202860564142861225147945467940119031879424331300460372867788277685658150257657957938475835058076937940615018235726085532900314406349147857524850161929754172526408391166247665362367710163538457237023575068622181104041853519089756999694416212224592699563583968665506893559707846526097828882737607374655501661277672173305493450462436015790256175985766051550668808141728514748121865736779328035625279045771572232345192195085252859167404880687382834082469613496494371009921) := by simp only [q11LiteralS005G007082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G007082FS48.c1 = N3.frac (5073937565141974118141934174588048282437460006521609719179542289712625131365083725931448778832610537374550742349595462007616290437988412546884085642989800840767852074155997010217437839865373738350319782345242051845493695439522068447126865710995170752439566017819490161968194235831304581413054025666177622141811739423289192175554312339753275002390339363141492955261788703936812349640634270116195449570747806811206846907062744120804964629267112848102511352917392518506231054627028299903603145526417162442710579784132147223373646693980056007609468013605301420796694229665755955665296816539461580864518561807819869956118980663919382379619039517901271324694528631819462180450410897941997603678688527049497819434177099889078632126741911) (5438345910197397225776446819227271503229160146183143176344366023346864596828549071815467218777081838678733132631361726554330039710133741931364961439962745338076588690239681175534549340305600065877633731382486733813139221106940984721798250219546937090570223007483192488150683716709235854624420420396305617749058824582316077134214792679287980213215312222357097968040862298888978575673108839885672943289803874391340431945571947993179130505796144690817029987941645890638818654516822467269539600611651907439761106559874120631884816534531349263575613869637014911213745465643931273374403630555120317863143654068671742624079282523993575335596147251067125940883604103186878659417786749080323061094111335030442246953658756367721367873258089) := by simp only [q11LiteralS005G007082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G007082FS48.s0 = N3.frac (-6434601051274658429875229685585734587443249490756773236675901374006119718740864638829873245286860091723970964672228661272679075756617810593272170627788469735065833252433240309694268818072861596783693948861847584050701053524677415212203441317852318144562605523848736636233699055445038444896367975350418535189967589161061308091722467217654434148316929010922691095912876944070576531532348836435455235420159808063585313768965384922194913923040266040089183212120888443659477796599541481069343735461134309372457333318947691773225779615661821451627125130095961609702282744502873312174515425523062416546797828114862950581414473637488794315676815833003578673707734580459967753742363429367866821548506090798879063725440000000) (6964761999486906716714173557536088367592541634764076467312772952861060358468222830863533705011834375262571646237101397666159110129817564969220726715628291020305682452571191251374150268421850875153762329245537253271817701888539287125154207969126029202860564142861225147945467940119031879424331300460372867788277685658150257657957938475835058076937940615018235726085532900314406349147857524850161929754172526408391166247665362367710163538457237023575068622181104041853519089756999694416212224592699563583968665506893559707846526097828882737607374655501661277672173305493450462436015790256175985766051550668808141728514748121865736779328035625279045771572232345192195085252859167404880687382834082469613496494371009921) := by simp only [q11LiteralS005G007082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G007082FS48.s1 = N3.frac (1957233717265746483215050925912503022253084421292461170604562906065005992498560462372617326679599451453559148235554885772055681232322973258607574046317034441405766305598868394232983492919302265356583535901420819024251293895697757149290570809764077933222216957066153614898757653745816158935393419532080678039444729406782864153417135241690919174363051212616627403656245396922504785692654581638890602996644037331134980419054201138070757175199385239725007291424756851325179903900536688652598439336407628457039757694761018375163233848874984165086252389654486511762405978986425750330362851319628043912831896022816898483179321777378331578408199095376866164477640412408108340392541658321434117374646446216733115641010342132807993480000000) (5438345910197397225776446819227271503229160146183143176344366023346864596828549071815467218777081838678733132631361726554330039710133741931364961439962745338076588690239681175534549340305600065877633731382486733813139221106940984721798250219546937090570223007483192488150683716709235854624420420396305617749058824582316077134214792679287980213215312222357097968040862298888978575673108839885672943289803874391340431945571947993179130505796144690817029987941645890638818654516822467269539600611651907439761106559874120631884816534531349263575613869637014911213745465643931273374403630555120317863143654068671742624079282523993575335596147251067125940883604103186878659417786749080323061094111335030442246953658756367721367873258089) := by simp only [q11LiteralS005G007082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G007082FS48.v.lo = N3.frac (-4310276255) (34359738368) := by simp only [q11LiteralS005G007082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G007082FS48.v.hi = N3.frac (-137928840073) (1099511627776) := by simp only [q11LiteralS005G007082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G007082FS48.d.lo = N3.frac (303740079315) (1099511627776) := by simp only [q11LiteralS005G007082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G007082FS48.d.hi = N3.frac (303740080233) (1099511627776) := by simp only [q11LiteralS005G007082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G007082P00.g.lo = N3.frac (112402248379) (549755813888) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G007082P00.g.hi = N3.frac (112402248381) (549755813888) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G007082P00.l.lo = N3.frac (835164299571) (2199023255552) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G007082P00.l.hi = N3.frac (835164299573) (2199023255552) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G007082P00.a.lo = N3.frac (738213267669) (1099511627776) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G007082P00.a.hi = N3.frac (738213267671) (1099511627776) := by simp only [q11EdgeS005G007082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G007082PE.getD 0 dflt).g.lo = q11EdgeS005G007082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G007082PE.getD 0 dflt).g.lo = N3.frac (112402248379) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G007082PE.getD 0 dflt).g.hi = q11EdgeS005G007082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G007082PE.getD 0 dflt).g.hi = N3.frac (112402248381) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G007082PE.getD 0 dflt).l.lo = q11EdgeS005G007082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G007082PE.getD 0 dflt).l.lo = N3.frac (835164299571) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G007082PE.getD 0 dflt).l.hi = q11EdgeS005G007082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G007082PE.getD 0 dflt).l.hi = N3.frac (835164299573) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G007082PE.getD 0 dflt).a.lo = q11EdgeS005G007082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G007082PE.getD 0 dflt).a.lo = N3.frac (738213267669) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G007082PE.getD 0 dflt).a.hi = q11EdgeS005G007082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G007082PE.getD 0 dflt).a.hi = N3.frac (738213267671) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (780837293592809 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-997843689996000 : Int) * 1 < (0 : Int) * 780837293592809 := by decide +kernel
  have hBridge38 : q11EdgeS005G007082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-997843689996000 : Int) * (835164299573 : Int) * (53658730231652239932391424 : Int) = (-26042607076213971474115875 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) = N3.frac (-26042607076213971474115875) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-997843689996000 : Int) * (835164299571 : Int) * (53658730231652239932391424 : Int) = (-26042607076151606243491125 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) = N3.frac (-26042607076151606243491125) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := by decide +kernel
  have hInt50 : 0 < (156167458718561800 : Int) := by decide +kernel
  have hInt51 : (0 : Int) * 156167458718561800 ≤ (4388259767246739 : Int) * 1 := by decide +kernel
  have hBridge52 : (0 : Rat) ≤ q11EdgeS005G007082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (4388259767246739 : Int) * (738213267669 : Int) * (171707936741287167783652556800 : Int) = (3239471582159620576574381391 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo) = N3.frac (3239471582159620576574381391) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (4388259767246739 : Int) * (738213267671 : Int) * (171707936741287167783652556800 : Int) = (3239471582168397096108874869 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi) = N3.frac (3239471582168397096108874869) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (4187998457104565067893964800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-26042607076213971474115875 : Int) * 171707936741287167783652556800 + (3239471582159620576574381391 : Int) * 53658730231652239932391424) * (4187998457104565067893964800 : Int) = (-1953582221017685076599912649 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) = N3.frac (-1953582221017685076599912649) (4187998457104565067893964800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-26042607076151606243491125 : Int) * 171707936741287167783652556800 + (3239471582168397096108874869 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-80096871061516742883062725131 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) = N3.frac (-80096871061516742883062725131) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G007082P01.g.lo = N3.frac (88108586127) (549755813888) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G007082P01.g.hi = N3.frac (88108586129) (549755813888) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G007082P01.l.lo = N3.frac (720458634305) (2199023255552) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G007082P01.l.hi = N3.frac (720458634307) (2199023255552) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G007082P01.a.lo = N3.frac (660603104919) (1099511627776) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G007082P01.a.hi = N3.frac (660603104921) (1099511627776) := by simp only [q11EdgeS005G007082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G007082PE.getD 1 dflt).g.lo = q11EdgeS005G007082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G007082PE.getD 1 dflt).g.lo = N3.frac (88108586127) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G007082PE.getD 1 dflt).g.hi = q11EdgeS005G007082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G007082PE.getD 1 dflt).g.hi = N3.frac (88108586129) (549755813888) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G007082PE.getD 1 dflt).l.lo = q11EdgeS005G007082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G007082PE.getD 1 dflt).l.lo = N3.frac (720458634305) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G007082PE.getD 1 dflt).l.hi = q11EdgeS005G007082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G007082PE.getD 1 dflt).l.hi = N3.frac (720458634307) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G007082PE.getD 1 dflt).a.lo = q11EdgeS005G007082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G007082PE.getD 1 dflt).a.lo = N3.frac (660603104919) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G007082PE.getD 1 dflt).a.hi = q11EdgeS005G007082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G007082PE.getD 1 dflt).a.hi = N3.frac (660603104921) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-997843689996000 : Int) * (720458634307 : Int) * (53658730231652239932391424 : Int) = (-22465784442074238696649125 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) = N3.frac (-22465784442074238696649125) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-997843689996000 : Int) * (720458634305 : Int) * (53658730231652239932391424 : Int) = (-22465784442011873466024375 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) = N3.frac (-22465784442011873466024375) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (4388259767246739 : Int) * (660603104919 : Int) * (171707936741287167783652556800 : Int) = (2898898027434324043377609141 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo) = N3.frac (2898898027434324043377609141) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4388259767246739 : Int) * (660603104921 : Int) * (171707936741287167783652556800 : Int) = (2898898027443100562912102619 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi) = N3.frac (2898898027443100562912102619) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-22465784442074238696649125 : Int) * 171707936741287167783652556800 + (2898898027434324043377609141 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-68991612187203239785899590859 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) = N3.frac (-68991612187203239785899590859) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-22465784442011873466024375 : Int) * 171707936741287167783652556800 + (2898898027443100562912102619 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-68991612186994894528365897381 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) = N3.frac (-68991612186994894528365897381) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G007082P02.g.lo = N3.frac (134612364523) (1099511627776) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G007082P02.g.hi = N3.frac (134612364527) (1099511627776) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G007082P02.l.lo = N3.frac (76530590819) (274877906944) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G007082P02.l.hi = N3.frac (612244726555) (2199023255552) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G007082P02.a.lo = N3.frac (71837096437) (137438953472) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G007082P02.a.hi = N3.frac (287348385749) (549755813888) := by simp only [q11EdgeS005G007082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G007082PE.getD 2 dflt).g.lo = q11EdgeS005G007082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G007082PE.getD 2 dflt).g.lo = N3.frac (134612364523) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G007082PE.getD 2 dflt).g.hi = q11EdgeS005G007082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G007082PE.getD 2 dflt).g.hi = N3.frac (134612364527) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G007082PE.getD 2 dflt).l.lo = q11EdgeS005G007082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G007082PE.getD 2 dflt).l.lo = N3.frac (76530590819) (274877906944) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G007082PE.getD 2 dflt).l.hi = q11EdgeS005G007082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G007082PE.getD 2 dflt).l.hi = N3.frac (612244726555) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G007082PE.getD 2 dflt).a.lo = q11EdgeS005G007082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G007082PE.getD 2 dflt).a.lo = N3.frac (71837096437) (137438953472) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G007082PE.getD 2 dflt).a.hi = q11EdgeS005G007082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G007082PE.getD 2 dflt).a.hi = N3.frac (287348385749) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-997843689996000 : Int) * (612244726555 : Int) * (53658730231652239932391424 : Int) = (-19091391785194787782618125 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) = N3.frac (-19091391785194787782618125) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-997843689996000 : Int) * (76530590819 : Int) * (6707341278956529991548928 : Int) = (-2386423973137654992085125 : Int) * 780837293592809 * 274877906944 := by decide +kernel
  have hBridge148 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) = N3.frac (-2386423973137654992085125) (6707341278956529991548928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (4388259767246739 : Int) * (71837096437 : Int) * (21463492092660895972956569600 : Int) = (315239840090311163516768943 : Int) * 156167458718561800 * 137438953472 := by decide +kernel
  have hBridge153 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo) = N3.frac (315239840090311163516768943) (21463492092660895972956569600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (4388259767246739 : Int) * (287348385749 : Int) * (85853968370643583891826278400 : Int) = (1260959360365632913834322511 : Int) * 156167458718561800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi) = N3.frac (1260959360365632913834322511) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-19091391785194787782618125 : Int) * 21463492092660895972956569600 + (315239840090311163516768943 : Int) * 53658730231652239932391424) * (21463492092660895972956569600 : Int) = (-7321316873987603949530481057 : Int) * 53658730231652239932391424 * 21463492092660895972956569600 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) = N3.frac (-7321316873987603949530481057) (21463492092660895972956569600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-2386423973137654992085125 : Int) * 85853968370643583891826278400 + (1260959360365632913834322511 : Int) * 6707341278956529991548928) * (85853968370643583891826278400 : Int) = (-29285267495796350984855277489 : Int) * 6707341278956529991548928 * 85853968370643583891826278400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) = N3.frac (-29285267495796350984855277489) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G007082P03.g.lo = N3.frac (99480296811) (1099511627776) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G007082P03.g.hi = N3.frac (99480296815) (1099511627776) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G007082P03.l.lo = N3.frac (513949697765) (2199023255552) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G007082P03.l.hi = N3.frac (513949697769) (2199023255552) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G007082P03.a.lo = N3.frac (480312185639) (1099511627776) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G007082P03.a.hi = N3.frac (480312185641) (1099511627776) := by simp only [q11EdgeS005G007082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G007082PE.getD 3 dflt).g.lo = q11EdgeS005G007082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G007082PE.getD 3 dflt).g.lo = N3.frac (99480296811) (1099511627776) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G007082PE.getD 3 dflt).g.hi = q11EdgeS005G007082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G007082PE.getD 3 dflt).g.hi = N3.frac (99480296815) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G007082PE.getD 3 dflt).l.lo = q11EdgeS005G007082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G007082PE.getD 3 dflt).l.lo = N3.frac (513949697765) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G007082PE.getD 3 dflt).l.hi = q11EdgeS005G007082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G007082PE.getD 3 dflt).l.hi = N3.frac (513949697769) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G007082PE.getD 3 dflt).a.lo = q11EdgeS005G007082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G007082PE.getD 3 dflt).a.lo = N3.frac (480312185639) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G007082PE.getD 3 dflt).a.hi = q11EdgeS005G007082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G007082PE.getD 3 dflt).a.hi = N3.frac (480312185641) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-997843689996000 : Int) * (513949697769 : Int) * (53658730231652239932391424 : Int) = (-16026295715442122775591375 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) = N3.frac (-16026295715442122775591375) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-997843689996000 : Int) * (513949697765 : Int) * (53658730231652239932391424 : Int) = (-16026295715317392314341875 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) = N3.frac (-16026295715317392314341875) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (4388259767246739 : Int) * (480312185639 : Int) * (171707936741287167783652556800 : Int) = (2107734639957970634485381221 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo) = N3.frac (2107734639957970634485381221) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (4388259767246739 : Int) * (480312185641 : Int) * (171707936741287167783652556800 : Int) = (2107734639966747154019874699 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi) = N3.frac (2107734639966747154019874699) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-16026295715442122775591375 : Int) * 171707936741287167783652556800 + (2107734639957970634485381221 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-49176411649456822247407018779 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) = N3.frac (-49176411649456822247407018779) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-16026295715317392314341875 : Int) * 171707936741287167783652556800 + (2107734639966747154019874699 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-49176411649048908251874125301 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) = N3.frac (-49176411649048908251874125301) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G007082P04.g.lo = N3.frac (70080458085) (1099511627776) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G007082P04.g.hi = N3.frac (70080458107) (1099511627776) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G007082P04.l.lo = N3.frac (429495058441) (2199023255552) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G007082P04.l.hi = N3.frac (107373764633) (549755813888) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G007082P04.a.lo = N3.frac (377725767945) (1099511627776) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G007082P04.a.hi = N3.frac (377725767947) (1099511627776) := by simp only [q11EdgeS005G007082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G007082PE.getD 4 dflt).g.lo = q11EdgeS005G007082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G007082PE.getD 4 dflt).g.lo = N3.frac (70080458085) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G007082PE.getD 4 dflt).g.hi = q11EdgeS005G007082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G007082PE.getD 4 dflt).g.hi = N3.frac (70080458107) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G007082PE.getD 4 dflt).l.lo = q11EdgeS005G007082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G007082PE.getD 4 dflt).l.lo = N3.frac (429495058441) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G007082PE.getD 4 dflt).l.hi = q11EdgeS005G007082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G007082PE.getD 4 dflt).l.hi = N3.frac (107373764633) (549755813888) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G007082PE.getD 4 dflt).a.lo = q11EdgeS005G007082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G007082PE.getD 4 dflt).a.lo = N3.frac (377725767945) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G007082PE.getD 4 dflt).a.hi = q11EdgeS005G007082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G007082PE.getD 4 dflt).a.hi = N3.frac (377725767947) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-997843689996000 : Int) * (107373764633 : Int) * (13414682557913059983097856 : Int) = (-3348194797192335022233375 : Int) * 780837293592809 * 549755813888 := by decide +kernel
  have hBridge239 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) = N3.frac (-3348194797192335022233375) (13414682557913059983097856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-997843689996000 : Int) * (429495058441 : Int) * (53658730231652239932391424 : Int) = (-13392779185931722095507375 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) = N3.frac (-13392779185931722095507375) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (4388259767246739 : Int) * (377725767945 : Int) * (34341587348257433556730511360 : Int) = (331511758105084289414396271 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo) = N3.frac (331511758105084289414396271) (34341587348257433556730511360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (4388259767246739 : Int) * (377725767947 : Int) * (171707936741287167783652556800 : Int) = (1657558790534197966606474833 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi) = N3.frac (1657558790534197966606474833) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (13414682557913059983097856 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-3348194797192335022233375 : Int) * 34341587348257433556730511360 + (331511758105084289414396271 : Int) * 13414682557913059983097856) * (34341587348257433556730511360 : Int) = (-8239866922707293367503043729 : Int) * 13414682557913059983097856 * 34341587348257433556730511360 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) = N3.frac (-8239866922707293367503043729) (34341587348257433556730511360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-13392779185931722095507375 : Int) * 171707936741287167783652556800 + (1657558790534197966606474833 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-41199334604447312739017125167 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) = N3.frac (-41199334604447312739017125167) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G007082P05.g.lo = N3.frac (45419263077) (1099511627776) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G007082P05.g.hi = N3.frac (45419263211) (1099511627776) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G007082P05.l.lo = N3.frac (362989850751) (2199023255552) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G007082P05.l.hi = N3.frac (362989851669) (2199023255552) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G007082P05.a.lo = N3.frac (133913013523) (549755813888) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G007082P05.a.hi = N3.frac (33478253381) (137438953472) := by simp only [q11EdgeS005G007082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G007082PE.getD 5 dflt).g.lo = q11EdgeS005G007082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G007082PE.getD 5 dflt).g.lo = N3.frac (45419263077) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G007082PE.getD 5 dflt).g.hi = q11EdgeS005G007082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G007082PE.getD 5 dflt).g.hi = N3.frac (45419263211) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G007082PE.getD 5 dflt).l.lo = q11EdgeS005G007082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G007082PE.getD 5 dflt).l.lo = N3.frac (362989850751) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G007082PE.getD 5 dflt).l.hi = q11EdgeS005G007082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G007082PE.getD 5 dflt).l.hi = N3.frac (362989851669) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G007082PE.getD 5 dflt).a.lo = q11EdgeS005G007082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G007082PE.getD 5 dflt).a.lo = N3.frac (133913013523) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G007082PE.getD 5 dflt).a.hi = q11EdgeS005G007082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G007082PE.getD 5 dflt).a.hi = N3.frac (33478253381) (137438953472) := hBridge281.trans hBridge270
  have hInt283 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-997843689996000 : Int) * (362989851669 : Int) * (53658730231652239932391424 : Int) = (-11318972906890489350103875 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) = N3.frac (-11318972906890489350103875) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-997843689996000 : Int) * (362989850751 : Int) * (53658730231652239932391424 : Int) = (-11318972878264848493343625 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) = N3.frac (-11318972878264848493343625) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (4388259767246739 : Int) * (133913013523 : Int) * (85853968370643583891826278400 : Int) = (587645089553749392184651497 : Int) * 156167458718561800 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo) = N3.frac (587645089553749392184651497) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (4388259767246739 : Int) * (33478253381 : Int) * (21463492092660895972956569600 : Int) = (146911272389534412987974559 : Int) * 156167458718561800 * 137438953472 := by decide +kernel
  have hBridge302 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi) = N3.frac (146911272389534412987974559) (21463492092660895972956569600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-11318972906890489350103875 : Int) * 85853968370643583891826278400 + (587645089553749392184651497 : Int) * 53658730231652239932391424) * (85853968370643583891826278400 : Int) = (-17522711561471033567981548503 : Int) * 53658730231652239932391424 * 85853968370643583891826278400 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) = N3.frac (-17522711561471033567981548503) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-11318972878264848493343625 : Int) * 21463492092660895972956569600 + (146911272389534412987974559 : Int) * 53658730231652239932391424) * (21463492092660895972956569600 : Int) = (-4380677878916404984349475441 : Int) * 53658730231652239932391424 * 21463492092660895972956569600 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) = N3.frac (-4380677878916404984349475441) (21463492092660895972956569600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G007082P06.g.lo = N3.frac (24253007805) (1099511627776) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G007082P06.g.hi = N3.frac (24253008091) (1099511627776) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G007082P06.l.lo = N3.frac (318232045239) (2199023255552) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G007082P06.l.hi = N3.frac (318232048793) (2199023255552) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G007082P06.a.lo = N3.frac (76101035741) (549755813888) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G007082P06.a.hi = N3.frac (38050517871) (274877906944) := by simp only [q11EdgeS005G007082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G007082PE.getD 6 dflt).g.lo = q11EdgeS005G007082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G007082PE.getD 6 dflt).g.lo = N3.frac (24253007805) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G007082PE.getD 6 dflt).g.hi = q11EdgeS005G007082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G007082PE.getD 6 dflt).g.hi = N3.frac (24253008091) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G007082PE.getD 6 dflt).l.lo = q11EdgeS005G007082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G007082PE.getD 6 dflt).l.lo = N3.frac (318232045239) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G007082PE.getD 6 dflt).l.hi = q11EdgeS005G007082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G007082PE.getD 6 dflt).l.hi = N3.frac (318232048793) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G007082PE.getD 6 dflt).a.lo = q11EdgeS005G007082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G007082PE.getD 6 dflt).a.lo = N3.frac (76101035741) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G007082PE.getD 6 dflt).a.hi = q11EdgeS005G007082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G007082PE.getD 6 dflt).a.hi = N3.frac (38050517871) (274877906944) := hBridge329.trans hBridge318
  have hInt331 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-997843689996000 : Int) * (318232048793 : Int) * (53658730231652239932391424 : Int) = (-9923307557581069936713375 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) = N3.frac (-9923307557581069936713375) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-997843689996000 : Int) * (318232045239 : Int) * (53658730231652239932391424 : Int) = (-9923307446758055116532625 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) = N3.frac (-9923307446758055116532625) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (4388259767246739 : Int) * (76101035741 : Int) * (85853968370643583891826278400 : Int) = (333951113388036425804698599 : Int) * 156167458718561800 * 549755813888 := by decide +kernel
  have hBridge345 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo) = N3.frac (333951113388036425804698599) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (4388259767246739 : Int) * (38050517871 : Int) * (42926984185321791945913139200 : Int) = (166975556696212342785972669 : Int) * 156167458718561800 * 274877906944 := by decide +kernel
  have hBridge350 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi) = N3.frac (166975556696212342785972669) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-9923307557581069936713375 : Int) * 85853968370643583891826278400 + (333951113388036425804698599 : Int) * 53658730231652239932391424) * (85853968370643583891826278400 : Int) = (-15543340978741675472936701401 : Int) * 53658730231652239932391424 * 85853968370643583891826278400 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) = N3.frac (-15543340978741675472936701401) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-9923307446758055116532625 : Int) * 42926984185321791945913139200 + (166975556696212342785972669 : Int) * 53658730231652239932391424) * (42926984185321791945913139200 : Int) = (-7771670400710231750440127331 : Int) * 53658730231652239932391424 * 42926984185321791945913139200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) = N3.frac (-7771670400710231750440127331) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G007082P07.g.lo = N3.frac (5126325205) (1099511627776) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G007082P07.g.hi = N3.frac (5126325209) (1099511627776) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G007082P07.l.lo = N3.frac (298092237245) (2199023255552) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G007082P07.l.hi = N3.frac (298092237269) (2199023255552) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G007082P07.a.lo = N3.frac (33101560411) (1099511627776) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G007082P07.a.hi = N3.frac (33101560413) (1099511627776) := by simp only [q11EdgeS005G007082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G007082PE.getD 7 dflt).g.lo = q11EdgeS005G007082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G007082PE.getD 7 dflt).g.lo = N3.frac (5126325205) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G007082PE.getD 7 dflt).g.hi = q11EdgeS005G007082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G007082PE.getD 7 dflt).g.hi = N3.frac (5126325209) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G007082PE.getD 7 dflt).l.lo = q11EdgeS005G007082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G007082PE.getD 7 dflt).l.lo = N3.frac (298092237245) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G007082PE.getD 7 dflt).l.hi = q11EdgeS005G007082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G007082PE.getD 7 dflt).l.hi = N3.frac (298092237269) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G007082PE.getD 7 dflt).a.lo = q11EdgeS005G007082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G007082PE.getD 7 dflt).a.lo = N3.frac (33101560411) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G007082PE.getD 7 dflt).a.hi = q11EdgeS005G007082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G007082PE.getD 7 dflt).a.hi = N3.frac (33101560413) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-997843689996000 : Int) * (298092237269 : Int) * (53658730231652239932391424 : Int) = (-9295295562364441051903875 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) = N3.frac (-9295295562364441051903875) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-997843689996000 : Int) * (298092237245 : Int) * (53658730231652239932391424 : Int) = (-9295295561616058284406875 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) = N3.frac (-9295295561616058284406875) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (4388259767246739 : Int) * (33101560411 : Int) * (171707936741287167783652556800 : Int) = (145258245784678730151249729 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo) = N3.frac (145258245784678730151249729) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (4388259767246739 : Int) * (33101560413 : Int) * (171707936741287167783652556800 : Int) = (145258245793455249685743207 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi) = N3.frac (145258245793455249685743207) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-9295295562364441051903875 : Int) * 171707936741287167783652556800 + (145258245784678730151249729 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-29599687553781532635941150271 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) = N3.frac (-29599687553781532635941150271) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-9295295561616058284406875 : Int) * 171707936741287167783652556800 + (145258245793455249685743207 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-29599687551377931260416256793 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) = N3.frac (-29599687551377931260416256793) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G007082P08.g.lo = N3.frac (-13551446787) (1099511627776) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G007082P08.g.hi = N3.frac (-6775723391) (549755813888) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G007082P08.l.lo = N3.frac (303951539751) (2199023255552) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G007082P08.l.hi = N3.frac (303951539781) (2199023255552) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G007082P08.a.lo = N3.frac (-86777988203) (1099511627776) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G007082P08.a.hi = N3.frac (-86777988201) (1099511627776) := by simp only [q11EdgeS005G007082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G007082PE.getD 8 dflt).g.lo = q11EdgeS005G007082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G007082PE.getD 8 dflt).g.lo = N3.frac (-13551446787) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G007082PE.getD 8 dflt).g.hi = q11EdgeS005G007082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G007082PE.getD 8 dflt).g.hi = N3.frac (-6775723391) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G007082PE.getD 8 dflt).l.lo = q11EdgeS005G007082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G007082PE.getD 8 dflt).l.lo = N3.frac (303951539751) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G007082PE.getD 8 dflt).l.hi = q11EdgeS005G007082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G007082PE.getD 8 dflt).l.hi = N3.frac (303951539781) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G007082PE.getD 8 dflt).a.lo = q11EdgeS005G007082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G007082PE.getD 8 dflt).a.lo = N3.frac (-86777988203) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G007082PE.getD 8 dflt).a.hi = q11EdgeS005G007082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G007082PE.getD 8 dflt).a.hi = N3.frac (-86777988201) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-997843689996000 : Int) * (303951539781 : Int) * (53658730231652239932391424 : Int) = (-9478003938594969554089875 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) = N3.frac (-9478003938594969554089875) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-997843689996000 : Int) * (303951539751 : Int) * (53658730231652239932391424 : Int) = (-9478003937659491094718625 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) = N3.frac (-9478003937659491094718625) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (4388259767246739 : Int) * (-86777988203 : Int) * (171707936741287167783652556800 : Int) = (-380804354313837042732220017 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo) = N3.frac (-380804354313837042732220017) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (4388259767246739 : Int) * (-86777988201 : Int) * (171707936741287167783652556800 : Int) = (-380804354305060523197726539 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi) = N3.frac (-380804354305060523197726539) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-9478003938594969554089875 : Int) * 171707936741287167783652556800 + (-380804354313837042732220017 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-30710416957817739615819820017 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo)) = N3.frac (-30710416957817739615819820017) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-9478003937659491094718625 : Int) * 171707936741287167783652556800 + (-380804354305060523197726539 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-30710416954815432026297326539 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi)) = N3.frac (-30710416954815432026297326539) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G007082F00.g.lo = N3.frac (167900639339) (274877906944) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G007082F00.g.hi = N3.frac (671602557361) (1099511627776) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G007082F00.l.lo = N3.frac (1541721231633) (2199023255552) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G007082F00.l.hi = N3.frac (1541721231635) (2199023255552) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G007082F00.a.lo = N3.frac (1063193050569) (1099511627776) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G007082F00.a.hi = N3.frac (1063193050571) (1099511627776) := by simp only [q11EdgeS005G007082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G007082FE.getD 0 dflt).g.lo = q11EdgeS005G007082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G007082FE.getD 0 dflt).g.lo = N3.frac (167900639339) (274877906944) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G007082FE.getD 0 dflt).g.hi = q11EdgeS005G007082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G007082FE.getD 0 dflt).g.hi = N3.frac (671602557361) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G007082FE.getD 0 dflt).l.lo = q11EdgeS005G007082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G007082FE.getD 0 dflt).l.lo = N3.frac (1541721231633) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G007082FE.getD 0 dflt).l.hi = q11EdgeS005G007082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G007082FE.getD 0 dflt).l.hi = N3.frac (1541721231635) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G007082FE.getD 0 dflt).a.lo = q11EdgeS005G007082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G007082FE.getD 0 dflt).a.lo = N3.frac (1063193050569) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G007082FE.getD 0 dflt).a.hi = q11EdgeS005G007082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G007082FE.getD 0 dflt).a.hi = N3.frac (1063193050571) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-997843689996000 : Int) * (1541721231635 : Int) * (53658730231652239932391424 : Int) = (-48074900084995195256983125 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) = N3.frac (-48074900084995195256983125) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-997843689996000 : Int) * (1541721231633 : Int) * (53658730231652239932391424 : Int) = (-48074900084932830026358375 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) = N3.frac (-48074900084932830026358375) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (4388259767246739 : Int) * (1063193050569 : Int) * (171707936741287167783652556800 : Int) = (4665567288628270347527344491 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo) = N3.frac (4665567288628270347527344491) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (4388259767246739 : Int) * (1063193050571 : Int) * (171707936741287167783652556800 : Int) = (4665567288637046867061837969 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi) = N3.frac (4665567288637046867061837969) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-48074900084995195256983125 : Int) * 171707936741287167783652556800 + (4665567288628270347527344491 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-149174112983356354474818655509 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) = N3.frac (-149174112983356354474818655509) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-48074900084932830026358375 : Int) * 171707936741287167783652556800 + (4665567288637046867061837969 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-149174112983148009217284962031 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) = N3.frac (-149174112983148009217284962031) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G007082F01.g.lo = N3.frac (1649936513317) (1099511627776) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G007082F01.g.hi = N3.frac (1649936513323) (1099511627776) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G007082F01.l.lo = N3.frac (2337790894495) (2199023255552) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G007082F01.l.hi = N3.frac (2337790894497) (2199023255552) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G007082F01.a.lo = N3.frac (1280221608447) (1099511627776) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G007082F01.a.hi = N3.frac (1280221608449) (1099511627776) := by simp only [q11EdgeS005G007082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G007082FE.getD 1 dflt).g.lo = q11EdgeS005G007082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G007082FE.getD 1 dflt).g.lo = N3.frac (1649936513317) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G007082FE.getD 1 dflt).g.hi = q11EdgeS005G007082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G007082FE.getD 1 dflt).g.hi = N3.frac (1649936513323) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G007082FE.getD 1 dflt).l.lo = q11EdgeS005G007082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G007082FE.getD 1 dflt).l.lo = N3.frac (2337790894495) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G007082FE.getD 1 dflt).l.hi = q11EdgeS005G007082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G007082FE.getD 1 dflt).l.hi = N3.frac (2337790894497) (2199023255552) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G007082FE.getD 1 dflt).a.lo = q11EdgeS005G007082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G007082FE.getD 1 dflt).a.lo = N3.frac (1280221608447) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G007082FE.getD 1 dflt).a.hi = q11EdgeS005G007082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G007082FE.getD 1 dflt).a.hi = N3.frac (1280221608449) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-997843689996000 : Int) * (2337790894497 : Int) * (53658730231652239932391424 : Int) = (-72898434143873000323500375 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge527 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) = N3.frac (-72898434143873000323500375) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-997843689996000 : Int) * (2337790894495 : Int) * (53658730231652239932391424 : Int) = (-72898434143810635092875625 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) = N3.frac (-72898434143810635092875625) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (4388259767246739 : Int) * (1280221608447 : Int) * (171707936741287167783652556800 : Int) = (5617944977507878051295604333 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo) = N3.frac (5617944977507878051295604333) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (4388259767246739 : Int) * (1280221608449 : Int) * (171707936741287167783652556800 : Int) = (5617944977516654570830097811 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi) = N3.frac (5617944977516654570830097811) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-72898434143873000323500375 : Int) * 171707936741287167783652556800 + (5617944977507878051295604333 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-227657044282885722983905595667 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) = N3.frac (-227657044282885722983905595667) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-72898434143810635092875625 : Int) * 171707936741287167783652556800 + (5617944977516654570830097811 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-227657044282677377726371902189 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) = N3.frac (-227657044282677377726371902189) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G007082F02.g.lo = N3.frac (1489750174259) (549755813888) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G007082F02.g.hi = N3.frac (2979500348527) (1099511627776) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G007082F02.l.lo = N3.frac (1477733224137) (1099511627776) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G007082F02.l.hi = N3.frac (2955466448277) (2199023255552) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G007082F02.a.lo = N3.frac (1393790408299) (1099511627776) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G007082F02.a.hi = N3.frac (1393790408301) (1099511627776) := by simp only [q11EdgeS005G007082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G007082FE.getD 2 dflt).g.lo = q11EdgeS005G007082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G007082FE.getD 2 dflt).g.lo = N3.frac (1489750174259) (549755813888) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G007082FE.getD 2 dflt).g.hi = q11EdgeS005G007082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G007082FE.getD 2 dflt).g.hi = N3.frac (2979500348527) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G007082FE.getD 2 dflt).l.lo = q11EdgeS005G007082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G007082FE.getD 2 dflt).l.lo = N3.frac (1477733224137) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G007082FE.getD 2 dflt).l.hi = q11EdgeS005G007082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G007082FE.getD 2 dflt).l.hi = N3.frac (2955466448277) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G007082FE.getD 2 dflt).a.lo = q11EdgeS005G007082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G007082FE.getD 2 dflt).a.lo = N3.frac (1393790408299) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G007082FE.getD 2 dflt).a.hi = q11EdgeS005G007082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G007082FE.getD 2 dflt).a.hi = N3.frac (1393790408301) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-997843689996000 : Int) * (2955466448277 : Int) * (53658730231652239932391424 : Int) = (-92159173325252936135527875 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) = N3.frac (-92159173325252936135527875) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (26829365115826119966195712 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-997843689996000 : Int) * (1477733224137 : Int) * (26829365115826119966195712 : Int) = (-46079586662579694144795375 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) = N3.frac (-46079586662579694144795375) (26829365115826119966195712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (4388259767246739 : Int) * (1393790408299 : Int) * (171707936741287167783652556800 : Int) = (6116314372712907057886286961 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo) = N3.frac (6116314372712907057886286961) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (4388259767246739 : Int) * (1393790408301 : Int) * (171707936741287167783652556800 : Int) = (6116314372721683577420780439 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi) = N3.frac (6116314372721683577420780439) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-92159173325252936135527875 : Int) * 171707936741287167783652556800 + (6116314372712907057886286961 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-288793040268096488575802913039 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) = N3.frac (-288793040268096488575802913039) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (26829365115826119966195712 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-46079586662579694144795375 : Int) * 171707936741287167783652556800 + (6116314372721683577420780439 : Int) * 26829365115826119966195712) * (171707936741287167783652556800 : Int) = (-288793040267788358949269619561 : Int) * 26829365115826119966195712 * 171707936741287167783652556800 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) = N3.frac (-288793040267788358949269619561) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G007082F03.g.lo = N3.frac (4584743605279) (1099511627776) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G007082F03.g.hi = N3.frac (2292371802951) (549755813888) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G007082F03.l.lo = N3.frac (215531956149) (137438953472) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G007082F03.l.hi = N3.frac (1724255649325) (1099511627776) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G007082F03.a.lo = N3.frac (1462245573405) (1099511627776) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G007082F03.a.hi = N3.frac (1462245573407) (1099511627776) := by simp only [q11EdgeS005G007082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G007082FE.getD 3 dflt).g.lo = q11EdgeS005G007082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G007082FE.getD 3 dflt).g.lo = N3.frac (4584743605279) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G007082FE.getD 3 dflt).g.hi = q11EdgeS005G007082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G007082FE.getD 3 dflt).g.hi = N3.frac (2292371802951) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G007082FE.getD 3 dflt).l.lo = q11EdgeS005G007082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G007082FE.getD 3 dflt).l.lo = N3.frac (215531956149) (137438953472) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G007082FE.getD 3 dflt).l.hi = q11EdgeS005G007082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G007082FE.getD 3 dflt).l.hi = N3.frac (1724255649325) (1099511627776) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G007082FE.getD 3 dflt).a.lo = q11EdgeS005G007082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G007082FE.getD 3 dflt).a.lo = N3.frac (1462245573405) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G007082FE.getD 3 dflt).a.hi = q11EdgeS005G007082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G007082FE.getD 3 dflt).a.hi = N3.frac (1462245573407) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (26829365115826119966195712 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-997843689996000 : Int) * (1724255649325 : Int) * (26829365115826119966195712 : Int) = (-53766800613090843332896875 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge623 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) = N3.frac (-53766800613090843332896875) (26829365115826119966195712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (3353670639478264995774464 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-997843689996000 : Int) * (215531956149 : Int) * (3353670639478264995774464 : Int) = (-6720850076117944437043875 : Int) * 780837293592809 * 137438953472 := by decide +kernel
  have hBridge628 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) = N3.frac (-6720850076117944437043875) (3353670639478264995774464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (4388259767246739 : Int) * (1462245573405 : Int) * (34341587348257433556730511360 : Int) = (1283342683921559941434275259 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo) = N3.frac (1283342683921559941434275259) (34341587348257433556730511360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (4388259767246739 : Int) * (1462245573407 : Int) * (171707936741287167783652556800 : Int) = (6416713419616576226705869773 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi) = N3.frac (6416713419616576226705869773) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (26829365115826119966195712 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-53766800613090843332896875 : Int) * 34341587348257433556730511360 + (1283342683921559941434275259 : Int) * 26829365115826119966195712) * (34341587348257433556730511360 : Int) = (-67538162100834719524673724741 : Int) * 26829365115826119966195712 * 34341587348257433556730511360 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)) = N3.frac (-67538162100834719524673724741) (34341587348257433556730511360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (3353670639478264995774464 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-6720850076117944437043875 : Int) * 171707936741287167783652556800 + (6416713419616576226705869773 : Int) * 3353670639478264995774464) * (171707936741287167783652556800 : Int) = (-337690810477622178949940530227 : Int) * 3353670639478264995774464 * 171707936741287167783652556800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)) = N3.frac (-337690810477622178949940530227) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G007082F04.g.lo = N3.frac (1603446129529) (274877906944) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G007082F04.g.hi = N3.frac (6413784518125) (1099511627776) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G007082F04.l.lo = N3.frac (3855716049085) (2199023255552) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G007082F04.l.hi = N3.frac (3855716049087) (2199023255552) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G007082F04.a.lo = N3.frac (1507687331175) (1099511627776) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G007082F04.a.hi = N3.frac (1507687331177) (1099511627776) := by simp only [q11EdgeS005G007082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G007082FE.getD 4 dflt).g.lo = q11EdgeS005G007082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G007082FE.getD 4 dflt).g.lo = N3.frac (1603446129529) (274877906944) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G007082FE.getD 4 dflt).g.hi = q11EdgeS005G007082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G007082FE.getD 4 dflt).g.hi = N3.frac (6413784518125) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G007082FE.getD 4 dflt).l.lo = q11EdgeS005G007082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G007082FE.getD 4 dflt).l.lo = N3.frac (3855716049085) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G007082FE.getD 4 dflt).l.hi = q11EdgeS005G007082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G007082FE.getD 4 dflt).l.hi = N3.frac (3855716049087) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G007082FE.getD 4 dflt).a.lo = q11EdgeS005G007082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G007082FE.getD 4 dflt).a.lo = N3.frac (1507687331175) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G007082FE.getD 4 dflt).a.hi = q11EdgeS005G007082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G007082FE.getD 4 dflt).a.hi = N3.frac (1507687331177) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-997843689996000 : Int) * (3855716049087 : Int) * (53658730231652239932391424 : Int) = (-120231310312430323338551625 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.hi) = N3.frac (-120231310312430323338551625) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-997843689996000 : Int) * (3855716049085 : Int) * (53658730231652239932391424 : Int) = (-120231310312367958107926875 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.lo) = N3.frac (-120231310312367958107926875) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (6868317469651486711346102272 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (4388259767246739 : Int) * (1507687331175 : Int) * (6868317469651486711346102272 : Int) = (264644946279314504025271533 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.lo) = N3.frac (264644946279314504025271533) (6868317469651486711346102272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (4388259767246739 : Int) * (1507687331177 : Int) * (171707936741287167783652556800 : Int) = (6616123656991639120166281803 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.hi) = N3.frac (6616123656991639120166281803) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (6868317469651486711346102272 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (6868317469651486711346102272 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-120231310312430323338551625 : Int) * 6868317469651486711346102272 + (264644946279314504025271533 : Int) * 53658730231652239932391424) * (6868317469651486711346102272 : Int) = (-15124962773711766883309336467 : Int) * 53658730231652239932391424 * 6868317469651486711346102272 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.lo)) = N3.frac (-15124962773711766883309336467) (6868317469651486711346102272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-120231310312367958107926875 : Int) * 171707936741287167783652556800 + (6616123656991639120166281803 : Int) * 53658730231652239932391424) * (171707936741287167783652556800 : Int) = (-378124069342585826825199718197 : Int) * 53658730231652239932391424 * 171707936741287167783652556800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.hi)) = N3.frac (-378124069342585826825199718197) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G007082E0.g.lo = N3.frac (86007478441) (274877906944) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G007082E0.g.hi = N3.frac (344029913791) (1099511627776) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G007082E0.l.lo = N3.frac (134181264979) (274877906944) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G007082E0.l.hi = N3.frac (1073450119871) (2199023255552) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G007082E0.a.lo = N3.frac (217656088407) (274877906944) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G007082E0.a.hi = N3.frac (870624353631) (1099511627776) := by simp only [q11EdgeS005G007082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-997843689996000 : Int) * (1073450119871 : Int) * (53658730231652239932391424 : Int) = (-33472982144960223859703625 : Int) * 780837293592809 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) = N3.frac (-33472982144960223859703625) (53658730231652239932391424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-997843689996000 : Int) * (134181264979 : Int) * (6707341278956529991548928 : Int) = (-4184122767968012732815125 : Int) * 780837293592809 * 274877906944 := by decide +kernel
  have hBridge712 : (q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) = N3.frac (-4184122767968012732815125) (6707341278956529991548928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (4388259767246739 : Int) * (217656088407 : Int) * (42926984185321791945913139200 : Int) = (955131455852737466766454773 : Int) * 156167458718561800 * 274877906944 := by decide +kernel
  have hBridge717 : (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo) = N3.frac (955131455852737466766454773) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (4388259767246739 : Int) * (870624353631 : Int) * (171707936741287167783652556800 : Int) = (3820525823424114646367559309 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi) = N3.frac (3820525823424114646367559309) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (53658730231652239932391424 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-33472982144960223859703625 : Int) * 42926984185321791945913139200 + (955131455852737466766454773 : Int) * 53658730231652239932391424) * (42926984185321791945913139200 : Int) = (-25823254260115441620996445227 : Int) * 53658730231652239932391424 * 42926984185321791945913139200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)) = N3.frac (-25823254260115441620996445227) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (6707341278956529991548928 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-4184122767968012732815125 : Int) * 171707936741287167783652556800 + (3820525823424114646367559309 : Int) * 6707341278956529991548928) * (171707936741287167783652556800 : Int) = (-103293017036557011313699640691 : Int) * 6707341278956529991548928 * 171707936741287167783652556800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)) = N3.frac (-103293017036557011313699640691) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G007082E2.g.lo = N3.frac (-197120392381) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G007082E2.g.hi = N3.frac (-197120392377) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G007082E2.l.lo = N3.frac (385639723471) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G007082E2.l.hi = N3.frac (24102482717) (68719476736) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G007082E2.a.lo = N3.frac (-696410962445) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G007082E2.a.hi = N3.frac (-696410962443) (1099511627776) := by simp only [q11EdgeS005G007082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (1676835319739132497887232 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-997843689996000 : Int) * (24102482717 : Int) * (1676835319739132497887232 : Int) = (-751578446637377993722875 : Int) * 780837293592809 * 68719476736 := by decide +kernel
  have hBridge743 : (q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) = N3.frac (-751578446637377993722875) (1676835319739132497887232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (26829365115826119966195712 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-997843689996000 : Int) * (385639723471 : Int) * (26829365115826119966195712 : Int) = (-12025255146166865284253625 : Int) * 780837293592809 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) = N3.frac (-12025255146166865284253625) (26829365115826119966195712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (4388259767246739 : Int) * (-696410962445 : Int) * (34341587348257433556730511360 : Int) = (-611206441593394638955543371 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo) = N3.frac (-611206441593394638955543371) (34341587348257433556730511360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (156167458718561800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (4388259767246739 : Int) * (-696410962443 : Int) * (171707936741287167783652556800 : Int) = (-3056032207958196675243223377 : Int) * 156167458718561800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi) = N3.frac (-3056032207958196675243223377) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (1676835319739132497887232 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-751578446637377993722875 : Int) * 34341587348257433556730511360 + (-611206441593394638955543371 : Int) * 1676835319739132497887232) * (34341587348257433556730511360 : Int) = (-16003533028726895950400023371 : Int) * 1676835319739132497887232 * 34341587348257433556730511360 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo)) = N3.frac (-16003533028726895950400023371) (34341587348257433556730511360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (26829365115826119966195712 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-12025255146166865284253625 : Int) * 171707936741287167783652556800 + (-3056032207958196675243223377 : Int) * 26829365115826119966195712) * (171707936741287167783652556800 : Int) = (-80017665143426134494466423377 : Int) * 26829365115826119966195712 * 171707936741287167783652556800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi)) = N3.frac (-80017665143426134494466423377) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (4187998457104565067893964800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-1953582221017685076599912649 : Int) * 171707936741287167783652556800 - (-68991612186994894528365897381 : Int) * 4187998457104565067893964800) * (42926984185321791945913139200 : Int) = (-2776314718682548403057630307 : Int) * 4187998457104565067893964800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))) = N3.frac (-2776314718682548403057630307) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (2682936511582611996619571200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-80096871061516742883062725131 : Int) * 171707936741287167783652556800 - (-68991612187203239785899590859 : Int) * 171707936741287167783652556800) * (2682936511582611996619571200 : Int) = (-173519669911148485893173973 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))) = N3.frac (-173519669911148485893173973) (2682936511582611996619571200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (1341468255791305998309785600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-2776314718682548403057630307 : Int) * (1341468255791305998309785600000000000000 : Int) = (-6478067676925946273801137383 : Int) * 93750000000 * 42926984185321791945913139200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)))) = N3.frac (-6478067676925946273801137383) (1341468255791305998309785600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (2682936511582611996619571200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (83841765986956624894361600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-173519669911148485893173973 : Int) * (83841765986956624894361600000000000000 : Int) = (-404879229792679800417405937 : Int) * 93750000000 * 2682936511582611996619571200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)))) = N3.frac (-404879229792679800417405937) (83841765986956624894361600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (1341468255791305998309785600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (1341468255791305998309785600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 1341468255791305998309785600000000000000 + (-6478067676925946273801137383 : Int) * 1) * (1341468255791305998309785600000000000000 : Int) = (-6478067676925946273801137383 : Int) * 1 * 1341468255791305998309785600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) = N3.frac (-6478067676925946273801137383) (1341468255791305998309785600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (83841765986956624894361600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (83841765986956624894361600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 83841765986956624894361600000000000000 + (-404879229792679800417405937 : Int) * 1) * (83841765986956624894361600000000000000 : Int) = (-404879229792679800417405937 : Int) * 1 * 83841765986956624894361600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) = N3.frac (-404879229792679800417405937) (83841765986956624894361600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-68991612187203239785899590859 : Int) * 85853968370643583891826278400 - (-29285267495796350984855277489 : Int) * 171707936741287167783652556800) * (171707936741287167783652556800 : Int) = (-10421077195610537816189035881 : Int) * 171707936741287167783652556800 * 85853968370643583891826278400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))) = N3.frac (-10421077195610537816189035881) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (6868317469651486711346102272 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-68991612186994894528365897381 : Int) * 21463492092660895972956569600 - (-7321316873987603949530481057 : Int) * 171707936741287167783652556800) * (6868317469651486711346102272 : Int) = (-416843087803762517284881957 : Int) * 171707936741287167783652556800 * 21463492092660895972956569600 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))) = N3.frac (-416843087803762517284881957) (6868317469651486711346102272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-10421077195610537816189035881 : Int) * (1 : Int) = (0 : Int) * 1 * 171707936741287167783652556800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (6868317469651486711346102272 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-416843087803762517284881957 : Int) * (1 : Int) = (0 : Int) * 1 * 6868317469651486711346102272 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (1341468255791305998309785600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (1341468255791305998309785600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-6478067676925946273801137383 : Int) * 1 + (0 : Int) * 1341468255791305998309785600000000000000) * (1341468255791305998309785600000000000000 : Int) = (-6478067676925946273801137383 : Int) * 1341468255791305998309785600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) = N3.frac (-6478067676925946273801137383) (1341468255791305998309785600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (83841765986956624894361600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (83841765986956624894361600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-404879229792679800417405937 : Int) * 1 + (0 : Int) * 83841765986956624894361600000000000000) * (83841765986956624894361600000000000000 : Int) = (-404879229792679800417405937 : Int) * 83841765986956624894361600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) = N3.frac (-404879229792679800417405937) (83841765986956624894361600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-7321316873987603949530481057 : Int) * 171707936741287167783652556800 - (-49176411649048908251874125301 : Int) * 21463492092660895972956569600) * (34341587348257433556730511360 : Int) = (-1878824668570384668873944631 : Int) * 21463492092660895972956569600 * 171707936741287167783652556800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))) = N3.frac (-1878824668570384668873944631) (34341587348257433556730511360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-29285267495796350984855277489 : Int) * 171707936741287167783652556800 - (-49176411649456822247407018779 : Int) * 85853968370643583891826278400) * (171707936741287167783652556800 : Int) = (-9394123342135879722303536199 : Int) * 85853968370643583891826278400 * 171707936741287167783652556800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))) = N3.frac (-9394123342135879722303536199) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (171707936741287167783652556800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-1878824668570384668873944631 : Int) * (171707936741287167783652556800000000000 : Int) = (-2698058767652908920863725111195625881 : Int) * 15000000000 * 34341587348257433556730511360 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)))) = N3.frac (-2698058767652908920863725111195625881) (171707936741287167783652556800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (858539683706435838918262784000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-9394123342135879722303536199 : Int) * (858539683706435838918262784000000000000 : Int) = (-13490293837236280602437255954307917449 : Int) * 15000000000 * 171707936741287167783652556800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)))) = N3.frac (-13490293837236280602437255954307917449) (858539683706435838918262784000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (1341468255791305998309785600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (171707936741287167783652556800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-6478067676925946273801137383 : Int) * 171707936741287167783652556800000000000 + (-2698058767652908920863725111195625881 : Int) * 1341468255791305998309785600000000000000) * (21463492092660895972956569600000000000000 : Int) = (-337257346060262697938780779280271433253 : Int) * 1341468255791305998309785600000000000000 * 171707936741287167783652556800000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) = N3.frac (-337257346060262697938780779280271433253) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (83841765986956624894361600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (858539683706435838918262784000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-404879229792679800417405937 : Int) * 858539683706435838918262784000000000000 + (-13490293837236280602437255954307917449 : Int) * 83841765986956624894361600000000000000) * (21463492092660895972956569600000000000000 : Int) = (-337257346034556097887857427764553856097 : Int) * 83841765986956624894361600000000000000 * 858539683706435838918262784000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) = N3.frac (-337257346034556097887857427764553856097) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-49176411649456822247407018779 : Int) * 171707936741287167783652556800 - (-41199334604447312739017125167 : Int) * 171707936741287167783652556800) * (42926984185321791945913139200 : Int) = (-1994269261252377377097473403 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))) = N3.frac (-1994269261252377377097473403) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (5365873023165223993239142400 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-49176411649048908251874125301 : Int) * 34341587348257433556730511360 - (-8239866922707293367503043729 : Int) * 171707936741287167783652556800) * (5365873023165223993239142400 : Int) = (-249283657359763794198715833 : Int) * 171707936741287167783652556800 * 34341587348257433556730511360 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))) = N3.frac (-249283657359763794198715833) (5365873023165223993239142400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (5365873023165223993239142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-1994269261252377377097473403 : Int) * (5365873023165223993239142400000000000000 : Int) = (-137564118313785056353416737363138810729 : Int) * 375000000000 * 42926984185321791945913139200 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)))) = N3.frac (-137564118313785056353416737363138810729) (5365873023165223993239142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (5365873023165223993239142400 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (670734127895652999154892800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-249283657359763794198715833 : Int) * (670734127895652999154892800000000000000 : Int) = (-17195514768751100253117175174743099219 : Int) * 375000000000 * 5365873023165223993239142400 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)))) = N3.frac (-17195514768751100253117175174743099219) (670734127895652999154892800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (5365873023165223993239142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-337257346060262697938780779280271433253 : Int) * 5365873023165223993239142400000000000000 + (-137564118313785056353416737363138810729 : Int) * 21463492092660895972956569600000000000000) * (21463492092660895972956569600000000000000 : Int) = (-887513819315402923352447728732826676169 : Int) * 21463492092660895972956569600000000000000 * 5365873023165223993239142400000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) = N3.frac (-887513819315402923352447728732826676169) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (670734127895652999154892800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (4292698418532179194591313920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-337257346034556097887857427764553856097 : Int) * 670734127895652999154892800000000000000 + (-17195514768751100253117175174743099219 : Int) * 21463492092660895972956569600000000000000) * (4292698418532179194591313920000000000000 : Int) = (-177502763726918261197521406671266606221 : Int) * 21463492092660895972956569600000000000000 * 670734127895652999154892800000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) = N3.frac (-177502763726918261197521406671266606221) (4292698418532179194591313920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-8239866922707293367503043729 : Int) * 21463492092660895972956569600 - (-4380677878916404984349475441 : Int) * 34341587348257433556730511360) * (171707936741287167783652556800 : Int) = (-6153911582205226962719415117 : Int) * 34341587348257433556730511360 * 21463492092660895972956569600 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))) = N3.frac (-6153911582205226962719415117) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-41199334604447312739017125167 : Int) * 85853968370643583891826278400 - (-17522711561471033567981548503 : Int) * 171707936741287167783652556800) * (171707936741287167783652556800 : Int) = (-6153911481505245603054028161 : Int) * 171707936741287167783652556800 * 85853968370643583891826278400 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))) = N3.frac (-6153911481505245603054028161) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (429269841853217919459131392000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-6153911582205226962719415117 : Int) * (429269841853217919459131392000000000000 : Int) = (-10701824216616662134706687390998054643 : Int) * 7500000000 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)))) = N3.frac (-10701824216616662134706687390998054643) (429269841853217919459131392000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (429269841853217919459131392000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-6153911481505245603054028161 : Int) * (429269841853217919459131392000000000000 : Int) = (-10701824041496580422136162718831977919 : Int) * 7500000000 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)))) = N3.frac (-10701824041496580422136162718831977919) (429269841853217919459131392000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (429269841853217919459131392000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-887513819315402923352447728732826676169 : Int) * 429269841853217919459131392000000000000 + (-10701824216616662134706687390998054643 : Int) * 21463492092660895972956569600000000000000) * (21463492092660895972956569600000000000000 : Int) = (-1422605030146236030087782098282729408319 : Int) * 21463492092660895972956569600000000000000 * 429269841853217919459131392000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) = N3.frac (-1422605030146236030087782098282729408319) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (4292698418532179194591313920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (429269841853217919459131392000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (4292698418532179194591313920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-177502763726918261197521406671266606221 : Int) * 429269841853217919459131392000000000000 + (-10701824041496580422136162718831977919 : Int) * 4292698418532179194591313920000000000000) * (4292698418532179194591313920000000000000 : Int) = (-284521004141884065418883033859586385411 : Int) * 4292698418532179194591313920000000000000 * 429269841853217919459131392000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) = N3.frac (-284521004141884065418883033859586385411) (4292698418532179194591313920000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-17522711561471033567981548503 : Int) * 42926984185321791945913139200 - (-7771670400710231750440127331 : Int) * 85853968370643583891826278400) * (85853968370643583891826278400 : Int) = (-1979370760050570067101293841 : Int) * 85853968370643583891826278400 * 42926984185321791945913139200 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))) = N3.frac (-1979370760050570067101293841) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-4380677878916404984349475441 : Int) * 85853968370643583891826278400 - (-15543340978741675472936701401 : Int) * 21463492092660895972956569600) * (85853968370643583891826278400 : Int) = (-1979370536923944464461200363 : Int) * 21463492092660895972956569600 * 85853968370643583891826278400 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))) = N3.frac (-1979370536923944464461200363) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (2682936511582611996619571200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-1979370760050570067101293841 : Int) * (2682936511582611996619571200000000000000 : Int) = (-53056836296218403470784395522647856857 : Int) * 93750000000 * 85853968370643583891826278400 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)))) = N3.frac (-53056836296218403470784395522647856857) (2682936511582611996619571200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (2682936511582611996619571200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-1979370536923944464461200363 : Int) * (2682936511582611996619571200000000000000 : Int) = (-53056830315331402985622354640211285251 : Int) * 93750000000 * 85853968370643583891826278400 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)))) = N3.frac (-53056830315331402985622354640211285251) (2682936511582611996619571200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (2682936511582611996619571200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (858539683706435838918262784000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-1422605030146236030087782098282729408319 : Int) * 2682936511582611996619571200000000000000 + (-53056836296218403470784395522647856857 : Int) * 21463492092660895972956569600000000000000) * (858539683706435838918262784000000000000 : Int) = (-73882388820639330314162290498556490527 : Int) * 21463492092660895972956569600000000000000 * 2682936511582611996619571200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))))) = N3.frac (-73882388820639330314162290498556490527) (858539683706435838918262784000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (4292698418532179194591313920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (2682936511582611996619571200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-284521004141884065418883033859586385411 : Int) * 2682936511582611996619571200000000000000 + (-53056830315331402985622354640211285251 : Int) * 4292698418532179194591313920000000000000) * (21463492092660895972956569600000000000000 : Int) = (-1847059663232071550979394006419622209063 : Int) * 4292698418532179194591313920000000000000 * 2682936511582611996619571200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))))) = N3.frac (-1847059663232071550979394006419622209063) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-15543340978741675472936701401 : Int) * 171707936741287167783652556800 - (-29599687551377931260416256793 : Int) * 85853968370643583891826278400) * (171707936741287167783652556800 : Int) = (-1486994406105419685457146009 : Int) * 85853968370643583891826278400 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi))) = N3.frac (-1486994406105419685457146009) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-7771670400710231750440127331 : Int) * 171707936741287167783652556800 - (-29599687553781532635941150271 : Int) * 42926984185321791945913139200) * (171707936741287167783652556800 : Int) = (-1486994049059394365819359053 : Int) * 42926984185321791945913139200 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo))) = N3.frac (-1486994049059394365819359053) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (5365873023165223993239142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-1486994406105419685457146009 : Int) * (5365873023165223993239142400000000000000 : Int) = (-46468575190298700368500672886097617997 : Int) * 93750000000 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)))) = N3.frac (-46468575190298700368500672886097617997) (5365873023165223993239142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (5365873023165223993239142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-1486994049059394365819359053 : Int) * (5365873023165223993239142400000000000000 : Int) = (-46468564032610409248835172284310213649 : Int) * 93750000000 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)))) = N3.frac (-46468564032610409248835172284310213649) (5365873023165223993239142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (858539683706435838918262784000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (5365873023165223993239142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-73882388820639330314162290498556490527 : Int) * 5365873023165223993239142400000000000000 + (-46468575190298700368500672886097617997 : Int) * 858539683706435838918262784000000000000) * (21463492092660895972956569600000000000000 : Int) = (-2032934021277178059328059954008302735163 : Int) * 858539683706435838918262784000000000000 * 5365873023165223993239142400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi))))) = N3.frac (-2032934021277178059328059954008302735163) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (5365873023165223993239142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-1847059663232071550979394006419622209063 : Int) * 5365873023165223993239142400000000000000 + (-46468564032610409248835172284310213649 : Int) * 21463492092660895972956569600000000000000) * (21463492092660895972956569600000000000000 : Int) = (-2032933919362513187974734695556863063659 : Int) * 21463492092660895972956569600000000000000 * 5365873023165223993239142400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo))))) = N3.frac (-2032933919362513187974734695556863063659) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-29599687553781532635941150271 : Int) * 171707936741287167783652556800 - (-30710416954815432026297326539 : Int) * 171707936741287167783652556800) * (42926984185321791945913139200 : Int) = (277682350258474847589044067 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))) = N3.frac (277682350258474847589044067) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-29599687551377931260416256793 : Int) * 171707936741287167783652556800 - (-30710416957817739615819820017 : Int) * 171707936741287167783652556800) * (21463492092660895972956569600 : Int) = (138841175804976044425445403 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))) = N3.frac (138841175804976044425445403) (21463492092660895972956569600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (1341468255791305998309785600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (277682350258474847589044067 : Int) * (1341468255791305998309785600000000000000 : Int) = (8677573445484778203738135477886985311 : Int) * 93750000000 * 42926984185321791945913139200 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi)))) = N3.frac (8677573445484778203738135477886985311) (1341468255791305998309785600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (670734127895652999154892800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (138841175804976044425445403 : Int) * (670734127895652999154892800000000000000 : Int) = (4338786743859220996360176828941518199 : Int) * 93750000000 * 21463492092660895972956569600 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo)))) = N3.frac (4338786743859220996360176828941518199) (670734127895652999154892800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (1341468255791305998309785600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-2032934021277178059328059954008302735163 : Int) * 1341468255791305998309785600000000000000 + (8677573445484778203738135477886985311 : Int) * 21463492092660895972956569600000000000000) * (21463492092660895972956569600000000000000 : Int) = (-1894092846149421608068249786362110970187 : Int) * 21463492092660895972956569600000000000000 * 1341468255791305998309785600000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))))) = N3.frac (-1894092846149421608068249786362110970187) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (670734127895652999154892800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-2032933919362513187974734695556863063659 : Int) * 670734127895652999154892800000000000000 + (4338786743859220996360176828941518199 : Int) * 21463492092660895972956569600000000000000) * (21463492092660895972956569600000000000000 : Int) = (-1894092743559018116091209037030734481291 : Int) * 21463492092660895972956569600000000000000 * 670734127895652999154892800000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))))) = N3.frac (-1894092743559018116091209037030734481291) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (1046999614276141266973491200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-227657044282885722983905595667 : Int) * 171707936741287167783652556800 - (-149174112983148009217284962031 : Int) * 171707936741287167783652556800) * (1046999614276141266973491200 : Int) = (-478554459144742157113540449 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi))) = N3.frac (-478554459144742157113540449) (1046999614276141266973491200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (4292698418532179194591313920 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-227657044282677377726371902189 : Int) * 171707936741287167783652556800 - (-149174112983356354474818655509 : Int) * 171707936741287167783652556800) * (4292698418532179194591313920 : Int) = (-1962073282483025581288831167 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo))) = N3.frac (-1962073282483025581288831167) (4292698418532179194591313920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (1046999614276141266973491200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (65437475892258829185843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-478554459144742157113540449 : Int) * (65437475892258829185843200000000000000 : Int) = (-23275156651837013616557538515204785053 : Int) * 187500000000 * 1046999614276141266973491200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)))) = N3.frac (-23275156651837013616557538515204785053) (65437475892258829185843200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (4292698418532179194591313920 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (268293651158261199661957120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-1962073282483025581288831167 : Int) * (268293651158261199661957120000000000000 : Int) = (-95428142272025097869308893993877277699 : Int) * 187500000000 * 4292698418532179194591313920 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)))) = N3.frac (-95428142272025097869308893993877277699) (268293651158261199661957120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (65437475892258829185843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (65437475892258829185843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 65437475892258829185843200000000000000 + (-23275156651837013616557538515204785053 : Int) * 1) * (65437475892258829185843200000000000000 : Int) = (-23275156651837013616557538515204785053 : Int) * 1 * 65437475892258829185843200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi))))) = N3.frac (-23275156651837013616557538515204785053) (65437475892258829185843200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (268293651158261199661957120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (268293651158261199661957120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 268293651158261199661957120000000000000 + (-95428142272025097869308893993877277699 : Int) * 1) * (268293651158261199661957120000000000000 : Int) = (-95428142272025097869308893993877277699 : Int) * 1 * 268293651158261199661957120000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo))))) = N3.frac (-95428142272025097869308893993877277699) (268293651158261199661957120000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (3434158734825743355673051136 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-288793040268096488575802913039 : Int) * 171707936741287167783652556800 - (-227657044282677377726371902189 : Int) * 171707936741287167783652556800) * (3434158734825743355673051136 : Int) = (-1222719919708382216988620217 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi))) = N3.frac (-1222719919708382216988620217) (3434158734825743355673051136) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-288793040267788358949269619561 : Int) * 171707936741287167783652556800 - (-227657044282885722983905595667 : Int) * 171707936741287167783652556800) * (85853968370643583891826278400 : Int) = (-30567997992451317982682011947 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo))) = N3.frac (-30567997992451317982682011947) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (3434158734825743355673051136 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (343415873482574335567305113600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-1222719919708382216988620217 : Int) * (343415873482574335567305113600000000000 : Int) = (-26576986204331713247043051898011828359 : Int) * 300000000000 * 3434158734825743355673051136 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)))) = N3.frac (-26576986204331713247043051898011828359) (343415873482574335567305113600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (8585396837064358389182627840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-30567997992451317982682011947 : Int) * (8585396837064358389182627840000000000000 : Int) = (-664424655102679793534550895423545330069 : Int) * 300000000000 * 85853968370643583891826278400 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)))) = N3.frac (-664424655102679793534550895423545330069) (8585396837064358389182627840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (65437475892258829185843200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (343415873482574335567305113600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-23275156651837013616557538515204785053 : Int) * 343415873482574335567305113600000000000 + (-26576986204331713247043051898011828359 : Int) * 65437475892258829185843200000000000000) * (42926984185321791945913139200000000000000 : Int) = (-18590626039146545088342126753225817539643 : Int) * 65437475892258829185843200000000000000 * 343415873482574335567305113600000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi))))) = N3.frac (-18590626039146545088342126753225817539643) (42926984185321791945913139200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (268293651158261199661957120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (8585396837064358389182627840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (8585396837064358389182627840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-95428142272025097869308893993877277699 : Int) * 8585396837064358389182627840000000000000 + (-664424655102679793534550895423545330069 : Int) * 268293651158261199661957120000000000000) * (8585396837064358389182627840000000000000 : Int) = (-3718125207807482925352435503227618216437 : Int) * 268293651158261199661957120000000000000 * 8585396837064358389182627840000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo))))) = N3.frac (-3718125207807482925352435503227618216437) (8585396837064358389182627840000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (10731746046330447986478284800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-67538162100834719524673724741 : Int) * 171707936741287167783652556800 - (-288793040267788358949269619561 : Int) * 34341587348257433556730511360) * (10731746046330447986478284800 : Int) = (-3056110639774077417131187759 : Int) * 34341587348257433556730511360 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi))) = N3.frac (-3056110639774077417131187759) (10731746046330447986478284800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-337690810477622178949940530227 : Int) * 171707936741287167783652556800 - (-288793040268096488575802913039 : Int) * 171707936741287167783652556800) * (42926984185321791945913139200 : Int) = (-12224442552381422593534404297 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo))) = N3.frac (-12224442552381422593534404297) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (10731746046330447986478284800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (5365873023165223993239142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-3056110639774077417131187759 : Int) * (5365873023165223993239142400000000000000 : Int) = (-6812616403799465175497265556501692051 : Int) * 500000000000 * 10731746046330447986478284800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)))) = N3.frac (-6812616403799465175497265556501692051) (5365873023165223993239142400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-12224442552381422593534404297 : Int) * (21463492092660895972956569600000000000000 : Int) = (-27250465600229178206867743893741996933 : Int) * 500000000000 * 42926984185321791945913139200 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)))) = N3.frac (-27250465600229178206867743893741996933) (21463492092660895972956569600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (5365873023165223993239142400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-18590626039146545088342126753225817539643 : Int) * 5365873023165223993239142400000000000000 + (-6812616403799465175497265556501692051 : Int) * 42926984185321791945913139200000000000000) * (42926984185321791945913139200000000000000 : Int) = (-18645126970376940809746104877677831076051 : Int) * 42926984185321791945913139200000000000000 * 5365873023165223993239142400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi))))) = N3.frac (-18645126970376940809746104877677831076051) (42926984185321791945913139200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (8585396837064358389182627840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-3718125207807482925352435503227618216437 : Int) * 21463492092660895972956569600000000000000 + (-27250465600229178206867743893741996933 : Int) * 8585396837064358389182627840000000000000) * (42926984185321791945913139200000000000000 : Int) = (-18645126970237872983175913003925575076051 : Int) * 8585396837064358389182627840000000000000 * 21463492092660895972956569600000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo))))) = N3.frac (-18645126970237872983175913003925575076051) (42926984185321791945913139200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (6868317469651486711346102272 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-15124962773711766883309336467 : Int) * 171707936741287167783652556800 - (-337690810477622178949940530227 : Int) * 6868317469651486711346102272) * (21463492092660895972956569600 : Int) = (-5054157358146499141599110181 : Int) * 6868317469651486711346102272 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi))) = N3.frac (-5054157358146499141599110181) (21463492092660895972956569600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-378124069342585826825199718197 : Int) * 34341587348257433556730511360 - (-67538162100834719524673724741 : Int) * 171707936741287167783652556800) * (42926984185321791945913139200 : Int) = (-10108314709603057300457773623 : Int) * 171707936741287167783652556800 * 34341587348257433556730511360 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo))) = N3.frac (-10108314709603057300457773623) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (21463492092660895972956569600 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-5054157358146499141599110181 : Int) * (1 : Int) = (0 : Int) * 1 * 21463492092660895972956569600 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-10108314709603057300457773623 : Int) * (1 : Int) = (0 : Int) * 1 * 42926984185321791945913139200 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-18645126970376940809746104877677831076051 : Int) * 1 + (0 : Int) * 42926984185321791945913139200000000000000) * (42926984185321791945913139200000000000000 : Int) = (-18645126970376940809746104877677831076051 : Int) * 42926984185321791945913139200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi))))) = N3.frac (-18645126970376940809746104877677831076051) (42926984185321791945913139200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-18645126970237872983175913003925575076051 : Int) * 1 + (0 : Int) * 42926984185321791945913139200000000000000) * (42926984185321791945913139200000000000000 : Int) = (-18645126970237872983175913003925575076051 : Int) * 42926984185321791945913139200000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo))))) = N3.frac (-18645126970237872983175913003925575076051) (42926984185321791945913139200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (4187998457104565067893964800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (17170793674128716778365255680 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-1953582221017685076599912649 : Int) * 171707936741287167783652556800 - (-30710416954815432026297326539 : Int) * 4187998457104565067893964800) * (17170793674128716778365255680 : Int) = (-4938645410690965611429909207 : Int) * 4187998457104565067893964800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))) = N3.frac (-4938645410690965611429909207) (17170793674128716778365255680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-80096871061516742883062725131 : Int) * 171707936741287167783652556800 - (-30710416957817739615819820017 : Int) * 171707936741287167783652556800) * (85853968370643583891826278400 : Int) = (-24693227051849501633621452557 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))) = N3.frac (-24693227051849501633621452557) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-25823254260115441620996445227 : Int) * 171707936741287167783652556800 - (-80017665143426134494466423377 : Int) * 42926984185321791945913139200) * (171707936741287167783652556800 : Int) = (-23275351897035631989519357531 : Int) * 42926984185321791945913139200 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi))) = N3.frac (-23275351897035631989519357531) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (34341587348257433556730511360 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-103293017036557011313699640691 : Int) * 34341587348257433556730511360 - (-16003533028726895950400023371 : Int) * 171707936741287167783652556800) * (42926984185321791945913139200 : Int) = (-5818837973230632890424880959 : Int) * 171707936741287167783652556800 * 34341587348257433556730511360 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo))) = N3.frac (-5818837973230632890424880959) (42926984185321791945913139200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (17170793674128716778365255680 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-4938645410690965611429909207 : Int) * 171707936741287167783652556800 + (-23275351897035631989519357531 : Int) * 17170793674128716778365255680) * (171707936741287167783652556800 : Int) = (-72661806003945288103818449601 : Int) * 17170793674128716778365255680 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi)))) = N3.frac (-72661806003945288103818449601) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (3434158734825743355673051136 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-24693227051849501633621452557 : Int) * 42926984185321791945913139200 + (-5818837973230632890424880959 : Int) * 85853968370643583891826278400) * (3434158734825743355673051136 : Int) = (-1453236119932430696578848579 : Int) * 85853968370643583891826278400 * 42926984185321791945913139200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo)))) = N3.frac (-1453236119932430696578848579) (3434158734825743355673051136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (312030200444502016000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-997843689996000 : Int) * (157148464642155793327314923 : Int) * (312030200444502016000000000000000000 : Int) = (-956156120949601661646565106006564697 : Int) * 780837293592809 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G007082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-956156120949601661646565106006564697) (312030200444502016000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (780837293592809 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (102345905745796661248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-997843689996000 : Int) * (1257187716482548928405104471 : Int) * (102345905745796661248000000000000000000 : Int) = (-313619207508147923114841266116129393029 : Int) * 780837293592809 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G007082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-313619207508147923114841266116129393029) (102345905745796661248000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-149174112983356354474818655509 : Int) * 171707936741287167783652556800 - (-103293017036557011313699640691 : Int) * 171707936741287167783652556800) * (85853968370643583891826278400 : Int) = (-22940547973399671580559507409 : Int) * 171707936741287167783652556800 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi))) = N3.frac (-22940547973399671580559507409) (85853968370643583891826278400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (42926984185321791945913139200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-149174112983148009217284962031 : Int) * 42926984185321791945913139200 - (-25823254260115441620996445227 : Int) * 171707936741287167783652556800) * (171707936741287167783652556800 : Int) = (-45881095942686242733299181123 : Int) * 171707936741287167783652556800 * 42926984185321791945913139200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo))) = N3.frac (-45881095942686242733299181123) (171707936741287167783652556800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (312030200444502016000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (85853968370643583891826278400 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (13100275935461972639744000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-956156120949601661646565106006564697 : Int) * 85853968370643583891826278400 + (-22940547973399671580559507409 : Int) * 312030200444502016000000000000000000) * (13100275935461972639744000000000000000000 : Int) = (-43643708406990750659114724403407981379473 : Int) * 312030200444502016000000000000000000 * 85853968370643583891826278400 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)))) = N3.frac (-43643708406990750659114724403407981379473) (13100275935461972639744000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (102345905745796661248000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (26200551870923945279488000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-313619207508147923114841266116129393029 : Int) * 171707936741287167783652556800 + (-45881095942686242733299181123 : Int) * 102345905745796661248000000000000000000) * (26200551870923945279488000000000000000000 : Int) = (-87287416771543607992280220620327513287299 : Int) * 102345905745796661248000000000000000000 * 171707936741287167783652556800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)))) = N3.frac (-87287416771543607992280220620327513287299) (26200551870923945279488000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (13100275935461972639744000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (13100275935461972639744000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-43643708406990750659114724403407981379473 : Int) * 1 + (0 : Int) * 13100275935461972639744000000000000000000) * (13100275935461972639744000000000000000000 : Int) = (-43643708406990750659114724403407981379473 : Int) * 13100275935461972639744000000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)))) + (0 : Rat)) = N3.frac (-43643708406990750659114724403407981379473) (13100275935461972639744000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (26200551870923945279488000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (26200551870923945279488000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-87287416771543607992280220620327513287299 : Int) * 1 + (0 : Int) * 26200551870923945279488000000000000000000) * (26200551870923945279488000000000000000000 : Int) = (-87287416771543607992280220620327513287299 : Int) * 26200551870923945279488000000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)))) + (0 : Rat)) = N3.frac (-87287416771543607992280220620327513287299) (26200551870923945279488000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (171707936741287167783652556800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (26200551870923945279488000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (13100275935461972639744000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-72661806003945288103818449601 : Int) * 26200551870923945279488000000000000000000 - (-87287416771543607992280220620327513287299 : Int) * 171707936741287167783652556800) * (13100275935461972639744000000000000000000 : Int) = (38100052532199318026305328693876525198337 : Int) * 171707936741287167783652556800 * 26200551870923945279488000000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)))) + (0 : Rat))) = N3.frac (38100052532199318026305328693876525198337) (13100275935461972639744000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (3434158734825743355673051136 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (13100275935461972639744000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (6550137967730986319872000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-1453236119932430696578848579 : Int) * 13100275935461972639744000000000000000000 - (-43643708406990750659114724403407981379473 : Int) * 3434158734825743355673051136) * (6550137967730986319872000000000000000000 : Int) = (19050026276988511360557788343442882291299 : Int) * 3434158734825743355673051136 * 13100275935461972639744000000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)))) + (0 : Rat))) = N3.frac (19050026276988511360557788343442882291299) (6550137967730986319872000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (10731746046330447986478284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-1894092846149421608068249786362110970187 : Int) * (10731746046330447986478284800000000000000 : Int) = (-1894092846149421608068249786362110970187 : Int) * 1 * 21463492092660895972956569600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi)))))) = N3.frac (-1894092846149421608068249786362110970187) (10731746046330447986478284800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (21463492092660895972956569600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (10731746046330447986478284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-1894092743559018116091209037030734481291 : Int) * (10731746046330447986478284800000000000000 : Int) = (-1894092743559018116091209037030734481291 : Int) * 1 * 21463492092660895972956569600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo)))))) = N3.frac (-1894092743559018116091209037030734481291) (10731746046330447986478284800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (13100275935461972639744000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (10731746046330447986478284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (6707341278956529991548928000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((38100052532199318026305328693876525198337 : Int) * 10731746046330447986478284800000000000000 - (-1894092743559018116091209037030734481291 : Int) * 13100275935461972639744000000000000000000) * (6707341278956529991548928000000000000000000 : Int) = (20691034861210437152025333939408989952355419 : Int) * 13100275935461972639744000000000000000000 * 10731746046330447986478284800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))))))) = N3.frac (20691034861210437152025333939408989952355419) (6707341278956529991548928000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (6550137967730986319872000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (10731746046330447986478284800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (6707341278956529991548928000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((19050026276988511360557788343442882291299 : Int) * 10731746046330447986478284800000000000000 - (-1894092846149421608068249786362110970187 : Int) * 6550137967730986319872000000000000000000) * (6707341278956529991548928000000000000000000 : Int) = (20691034936479624138253831380161830822657051 : Int) * 6550137967730986319872000000000000000000 * 10731746046330447986478284800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))))))) = N3.frac (20691034936479624138253831380161830822657051) (6707341278956529991548928000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (6707341278956529991548928000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((20691034861210437152025333939408989952355419 : Int) * 42926984185321791945913139200000000000000 - (-18645126970237872983175913003925575076051 : Int) * 6707341278956529991548928000000000000000000) * (26829365115826119966195712000000000000000000 : Int) = (94417343801240419222586281385089444231953551 : Int) * 6707341278956529991548928000000000000000000 * 42926984185321791945913139200000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)))))) = N3.frac (94417343801240419222586281385089444231953551) (26829365115826119966195712000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (6707341278956529991548928000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (42926984185321791945913139200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((20691034936479624138253831380161830822657051 : Int) * 42926984185321791945913139200000000000000 - (-18645126970376940809746104877677831076051 : Int) * 6707341278956529991548928000000000000000000) * (26829365115826119966195712000000000000000000 : Int) = (94417344102404084559106641069195967713160079 : Int) * 6707341278956529991548928000000000000000000 * 42926984185321791945913139200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)))))) = N3.frac (94417344102404084559106641069195967713160079) (26829365115826119966195712000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (303740079315 : Int) * (549755813888 : Int) = (303740079315 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G007082FS48.d.lo) = N3.frac (303740079315) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (303740080233 : Int) * (549755813888 : Int) = (303740080233 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G007082FS48.d.hi) = N3.frac (303740080233) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((94417343801240419222586281385089444231953551 : Int) * 549755813888 - (303740080233 : Int) * 26829365115826119966195712000000000000000000) * (26829365115826119966195712000000000000000000 : Int) = (79594119913440520316846000322589444231953551 : Int) * 26829365115826119966195712000000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G007082FS48.d.hi)) = N3.frac (79594119913440520316846000322589444231953551) (26829365115826119966195712000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((94417344102404084559106641069195967713160079 : Int) * 549755813888 - (303740079315 : Int) * 26829365115826119966195712000000000000000000) * (26829365115826119966195712000000000000000000 : Int) = (79594120259404725373253776381695967713160079 : Int) * 26829365115826119966195712000000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G007082FS48.d.lo)) = N3.frac (79594120259404725373253776381695967713160079) (26829365115826119966195712000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G007082D.lo = N3.frac (79594119913440520316846000322589444231953551) (26829365115826119966195712000000000000000000) := by simp only [q11EdgeS005G007082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G007082D.hi = N3.frac (79594120259404725373253776381695967713160079) (26829365115826119966195712000000000000000000) := by simp only [q11EdgeS005G007082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (79594119913440520316846000322589444231953551 : Int) * 26829365115826119966195712000000000000000000 = (79594119913440520316846000322589444231953551 : Int) * 26829365115826119966195712000000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.hi)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G007082FS48.d.hi)) = q11EdgeS005G007082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (26829365115826119966195712000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (79594120259404725373253776381695967713160079 : Int) * 26829365115826119966195712000000000000000000 = (79594120259404725373253776381695967713160079 : Int) * 26829365115826119966195712000000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E2.l.hi) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E2.a.lo)))) - (((q11EdgeS005G007082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * q11EdgeS005G007082E0.l.lo) + (q11EdgeS005G007082Yp * q11EdgeS005G007082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 0 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 5 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 6 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 7 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082PE.getD 8 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 0 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 1 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 2 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 4 dflt).l.hi) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G007082Xp * (q11EdgeS005G007082FE.getD 3 dflt).l.lo) + (q11EdgeS005G007082Yp * (q11EdgeS005G007082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G007082FS48.d.lo)) = q11EdgeS005G007082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G007082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G007082C q11LiteralS005G007082S = q11EdgeS005G007082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G007082C q11LiteralS005G007082S q11EdgeS005G007082X q11EdgeS005G007082Y q11EdgeS005G007082PE q11EdgeS005G007082FE q11EdgeS005G007082E0 q11EdgeS005G007082E2 q11LiteralS005G007082FS48 q11EdgeS005G007082W
    q11EdgeS005G007082X_exact q11EdgeS005G007082Y_exact q11EdgeS005G007082PE_exact q11EdgeS005G007082FE_exact q11EdgeS005G007082E0_exact q11EdgeS005G007082E2_exact q11LiteralS005G007082FS48_exact q11EdgeS005G007082WCore_exact
theorem q11EdgeS005G007082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G007082C q11LiteralS005G007082S = (q11EdgeS005G007082W, q11EdgeS005G007082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G007082C q11LiteralS005G007082S q11EdgeS005G007082X q11EdgeS005G007082Y q11EdgeS005G007082Xp q11EdgeS005G007082Yp q11EdgeS005G007082PE q11EdgeS005G007082FE q11EdgeS005G007082E0 q11EdgeS005G007082E2 q11LiteralS005G007082FS48 q11EdgeS005G007082W q11EdgeS005G007082D
    q11EdgeS005G007082X_exact q11EdgeS005G007082Y_exact q11EdgeS005G007082Xp_exact q11EdgeS005G007082Yp_exact q11EdgeS005G007082PE_exact q11EdgeS005G007082FE_exact q11EdgeS005G007082E0_exact q11EdgeS005G007082E2_exact q11LiteralS005G007082FS48_exact q11EdgeS005G007082WCore_exact q11EdgeS005G007082DCore_exact
def q11EdgeS005G007082TAtanMagnitude : Rat := ((19515053 : Rat) / 20000000)
def q11EdgeS005G007082TAtanReduced : Rat := ((19515053 : Rat) / 20000000)
def q11EdgeS005G007082TAtanRatio : Rat := ((18060212 : Rat) / 138545159)
def q11EdgeS005G007082TAtanDown : Rat := ((143328090547 : Rat) / 1099511627776)
def q11EdgeS005G007082TAtanUp : Rat := ((35832022637 : Rat) / 274877906944)
def q11EdgeS005G007082TAtanIndex : Nat := 3
theorem q11EdgeS005G007082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G007082T = q11EdgeS005G007082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G007082T = N3.frac (19515053) (20000000) := by simp only [q11LiteralS005G007082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (20000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 20000000 ≤ (19515053 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G007082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G007082TAtanMagnitude = N3.frac (19515053) (20000000) := by simp only [q11EdgeS005G007082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (20000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (20000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (19515053 : Int) * 20000000 = (19515053 : Int) * 20000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G007082T = q11EdgeS005G007082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G007082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G007082TAtanMagnitude = q11EdgeS005G007082TAtanReduced := by
  have hBridge1 : q11EdgeS005G007082TAtanMagnitude = N3.frac (19515053) (20000000) := by simp only [q11EdgeS005G007082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G007082TAtanReduced = N3.frac (19515053) (20000000) := by simp only [q11EdgeS005G007082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (20000000 : Int) := by decide +kernel
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : (19515053 : Int) * 1 ≤ (1 : Int) * 20000000 := by decide +kernel
  have hBridge7 : q11EdgeS005G007082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS005G007082TAtanMagnitude) = q11EdgeS005G007082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS005G007082TAtanMagnitude) = N3.frac (19515053) (20000000) := hBridge8.trans hBridge1
  have hInt10 : (20000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (20000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (19515053 : Int) * 20000000 = (19515053 : Int) * 20000000 := by decide +kernel
  have hBridge13 : (q11AtanPArg082 q11EdgeS005G007082TAtanMagnitude) = q11EdgeS005G007082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G007082TAtanIndex_exact : atIdx q11EdgeS005G007082TAtanReduced = q11EdgeS005G007082TAtanIndex := by
  have hBridge1 : q11EdgeS005G007082TAtanReduced = N3.frac (19515053) (20000000) := by simp only [q11EdgeS005G007082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (20000000 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 20000000 ≤ (19515053 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (20000000 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 20000000 ≤ (19515053 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (20000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 20000000 ≤ (19515053 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G007082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G007082TAtanIndex]
theorem q11EdgeS005G007082TAtanRatio_exact : (q11EdgeS005G007082TAtanReduced - (q11EdgeS005G007082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G007082TAtanReduced * ((q11EdgeS005G007082TAtanIndex : Rat) / 4)) = q11EdgeS005G007082TAtanRatio := by
  have hBridge1 : q11EdgeS005G007082TAtanReduced = N3.frac (19515053) (20000000) := by simp only [q11EdgeS005G007082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G007082TAtanRatio = N3.frac (18060212) (138545159) := by simp only [q11EdgeS005G007082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G007082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G007082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G007082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G007082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (20000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (20000000 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((19515053 : Int) * 4 - (3 : Int) * 20000000) * (20000000 : Int) = (4515053 : Int) * 20000000 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G007082TAtanReduced - ((q11EdgeS005G007082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (4515053) (20000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (20000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (80000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (19515053 : Int) * (3 : Int) * (80000000 : Int) = (58545159 : Int) * 20000000 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G007082TAtanReduced * ((q11EdgeS005G007082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (58545159) (80000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (80000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 80000000 + (58545159 : Int) * 1) * (80000000 : Int) = (138545159 : Int) * 1 * 80000000 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G007082TAtanReduced * ((q11EdgeS005G007082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (138545159) (80000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (80000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (138545159 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (138545159 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (4515053 : Int) * 80000000 * (138545159 : Int) = (18060212 : Int) * 20000000 * (138545159 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G007082TAtanReduced - ((q11EdgeS005G007082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082TAtanReduced * ((q11EdgeS005G007082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (18060212) (138545159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (138545159 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (138545159 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (18060212 : Int) * 138545159 = (18060212 : Int) * 138545159 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G007082TAtanReduced - ((q11EdgeS005G007082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G007082TAtanReduced * ((q11EdgeS005G007082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G007082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G007082TAtanDown_exact : rdn q11EdgeS005G007082TAtanRatio = q11EdgeS005G007082TAtanDown := by
  have hBridge1 : q11EdgeS005G007082TAtanRatio = N3.frac (18060212) (138545159) := by simp only [q11EdgeS005G007082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (138545159 : Nat) := by decide +kernel
  have hInt3 : (143328090547 : Int) * 138545159 ≤ (18060212 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (18060212 : Int) * 1099511627776 < ((143328090547 : Int)+1) * 138545159 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G007082TAtanRatio * (1099511627776 : Rat)⌋ = (143328090547 : Int) := N3.floor_mul (143328090547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G007082TAtanRatio) = N3.frac (143328090547) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (143328090547 : Int) * 1099511627776 = (143328090547 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G007082TAtanRatio) = q11EdgeS005G007082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G007082TAtanUp_exact : rup q11EdgeS005G007082TAtanRatio = q11EdgeS005G007082TAtanUp := by
  have hBridge1 : q11EdgeS005G007082TAtanRatio = N3.frac (18060212) (138545159) := by simp only [q11EdgeS005G007082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G007082TAtanRatio) = N3.frac (-18060212) (138545159) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (18060212) (138545159))
  have hInt3 : 0 < (138545159 : Nat) := by decide +kernel
  have hInt4 : (-143328090548 : Int) * 138545159 ≤ (-18060212 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-18060212 : Int) * 1099511627776 < ((-143328090548 : Int)+1) * 138545159 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G007082TAtanRatio) * (1099511627776 : Rat)⌋ = (-143328090548 : Int) := N3.floor_mul (-143328090548 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G007082TAtanRatio) = N3.frac (143328090548) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G007082TAtanUp = N3.frac (35832022637) (274877906944) := by simp only [q11EdgeS005G007082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (143328090548 : Int) * 274877906944 = (35832022637 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G007082TAtanRatio) = q11EdgeS005G007082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G007082TAtanH0 : Rat := ((8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G007082TAtanH1 : Rat := ((2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G007082TAtanH2 : Rat := ((1209757051374346295151758520803410298937387117322163474897351791986543003613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G007082TAtanH3 : Rat := ((142802962162173777216213541210855582174050284554159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G007082TAtanH4 : Rat := ((13113297541902279644935055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G007082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G007082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G007082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G007082TAtanP1 : Rat := ((20542941539849030759209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G007082TAtanP2 : Rat := ((422012447109654867024207398995385010938305681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G007082TAtanP3 : Rat := ((8669377030062271004110269724796966357053016060218791500799547766329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G007082TAtanP4 : Rat := ((178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G007082TAtanP5 : Rat := ((3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G007082TAtanP6 : Rat := ((75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G007082TAtanH6_exact : hsum (-q11EdgeS005G007082TAtanDown ^ 2) 6 0 = q11EdgeS005G007082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G007082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G007082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G007082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G007082TAtanH5_exact : hsum (-q11EdgeS005G007082TAtanDown ^ 2) 5 1 = q11EdgeS005G007082TAtanH5 := by
  have hBridge1 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (-20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G007082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-20542941539849030759209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH6)) = q11EdgeS005G007082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G007082TAtanDown ^ 2) 5 0 q11EdgeS005G007082TAtanH6 q11EdgeS005G007082TAtanH5
    q11EdgeS005G007082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_7f7fd8aac76f7a95 : q11EdgeS005G007082TAtanH4 = N3.frac (13113297541902279644935055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanH4_exact : hsum (-q11EdgeS005G007082TAtanDown ^ 2) 4 2 = q11EdgeS005G007082TAtanH4 := by
  have hBridge1 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (-20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G007082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-20542941539849030759209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-20542941539849030759209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH5) = N3.frac (-20542941539849030759209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-20542941539849030759209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13113297541902279644935055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH5)) = N3.frac (13113297541902279644935055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082TAtanH4 = N3.frac (13113297541902279644935055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f7fd8aac76f7a95
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13113297541902279644935055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13113297541902279644935055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH5)) = q11EdgeS005G007082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G007082TAtanDown ^ 2) 4 1 q11EdgeS005G007082TAtanH5 q11EdgeS005G007082TAtanH4
    q11EdgeS005G007082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_6a8d60d568a4b956 : q11EdgeS005G007082TAtanH3 = N3.frac (142802962162173777216213541210855582174050284554159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanH3_exact : hsum (-q11EdgeS005G007082TAtanDown ^ 2) 3 3 = q11EdgeS005G007082TAtanH3 := by
  have hBridge1 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (-20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082TAtanH4 = N3.frac (13113297541902279644935055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7f7fd8aac76f7a95
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-20542941539849030759209 : Int) * (13113297541902279644935055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-269385704797944526564465318293776681698148171495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH4) = N3.frac (-269385704797944526564465318293776681698148171495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-269385704797944526564465318293776681698148171495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142802962162173777216213541210855582174050284554159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH4)) = N3.frac (142802962162173777216213541210855582174050284554159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082TAtanH3 = N3.frac (142802962162173777216213541210855582174050284554159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a8d60d568a4b956
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (142802962162173777216213541210855582174050284554159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142802962162173777216213541210855582174050284554159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH4)) = q11EdgeS005G007082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G007082TAtanDown ^ 2) 3 2 q11EdgeS005G007082TAtanH4 q11EdgeS005G007082TAtanH3
    q11EdgeS005G007082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_90b28cb0909e3f71 : q11EdgeS005G007082TAtanH2 = N3.frac (1209757051374346295151758520803410298937387117322163474897351791986543003613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanH2_exact : hsum (-q11EdgeS005G007082TAtanDown ^ 2) 2 4 = q11EdgeS005G007082TAtanH2 := by
  have hBridge1 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (-20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082TAtanH3 = N3.frac (142802962162173777216213541210855582174050284554159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a8d60d568a4b956
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-20542941539849030759209 : Int) * (142802962162173777216213541210855582174050284554159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2933592903414809049893329442286446506211844642528092616184261101848500231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH3) = N3.frac (-2933592903414809049893329442286446506211844642528092616184261101848500231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2933592903414809049893329442286446506211844642528092616184261101848500231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1209757051374346295151758520803410298937387117322163474897351791986543003613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH3)) = N3.frac (1209757051374346295151758520803410298937387117322163474897351791986543003613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082TAtanH2 = N3.frac (1209757051374346295151758520803410298937387117322163474897351791986543003613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90b28cb0909e3f71
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1209757051374346295151758520803410298937387117322163474897351791986543003613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1209757051374346295151758520803410298937387117322163474897351791986543003613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH3)) = q11EdgeS005G007082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G007082TAtanDown ^ 2) 2 3 q11EdgeS005G007082TAtanH3 q11EdgeS005G007082TAtanH2
    q11EdgeS005G007082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_baa4e51bb52f2768 : q11EdgeS005G007082TAtanH1 = N3.frac (2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanH1_exact : hsum (-q11EdgeS005G007082TAtanDown ^ 2) 1 5 = q11EdgeS005G007082TAtanH1 := by
  have hBridge1 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (-20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082TAtanH2 = N3.frac (1209757051374346295151758520803410298937387117322163474897351791986543003613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90b28cb0909e3f71
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-20542941539849030759209 : Int) * (1209757051374346295151758520803410298937387117322163474897351791986543003613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-24851968383803336493430616877748347015690411639304077923992164298830949803225216029075872620022117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH2) = N3.frac (-24851968383803336493430616877748347015690411639304077923992164298830949803225216029075872620022117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-24851968383803336493430616877748347015690411639304077923992164298830949803225216029075872620022117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH2)) = N3.frac (2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082TAtanH1 = N3.frac (2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_baa4e51bb52f2768
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH2)) = q11EdgeS005G007082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G007082TAtanDown ^ 2) 1 4 q11EdgeS005G007082TAtanH2 q11EdgeS005G007082TAtanH1
    q11EdgeS005G007082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_080e1504142a245a : q11EdgeS005G007082TAtanH0 = N3.frac (8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanH0_exact : hsum (-q11EdgeS005G007082TAtanDown ^ 2) 0 6 = q11EdgeS005G007082TAtanH0 := by
  have hBridge1 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (-20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G007082TAtanH1 = N3.frac (2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_baa4e51bb52f2768
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-20542941539849030759209 : Int) * (2442213058104847808672819453748084345350433311682629871364840892735832833473414619247445337791723163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-50170240080503812672930879782369695015273358702576677312998043968451416540710072317591056632050774474960202033598240858067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH1) = N3.frac (-50170240080503812672930879782369695015273358702576677312998043968451416540710072317591056632050774474960202033598240858067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-50170240080503812672930879782369695015273358702576677312998043968451416540710072317591056632050774474960202033598240858067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH1)) = N3.frac (8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G007082TAtanH0 = N3.frac (8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_080e1504142a245a
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G007082TAtanDown ^ 2)) * q11EdgeS005G007082TAtanH1)) = q11EdgeS005G007082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G007082TAtanDown ^ 2) 0 5 q11EdgeS005G007082TAtanH1 q11EdgeS005G007082TAtanH0
    q11EdgeS005G007082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G007082TAtanP0_exact : (q11EdgeS005G007082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G007082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G007082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G007082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_81ad459a65c6e96b : q11EdgeS005G007082TAtanP1 = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanP1_exact : (q11EdgeS005G007082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G007082TAtanP1 := by
  have hBridge1 : q11EdgeS005G007082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G007082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge9 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (20542941539849030759209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G007082TAtanP0 * (q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G007082TAtanP1 = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81ad459a65c6e96b
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20542941539849030759209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (20542941539849030759209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082TAtanP0 * (q11EdgeS005G007082TAtanDown ^ 2)) = q11EdgeS005G007082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082TAtanDown ^ 2) 0 q11EdgeS005G007082TAtanP0 q11EdgeS005G007082TAtanP1 q11EdgeS005G007082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_ab35f7a83150d7bf : q11EdgeS005G007082TAtanP2 = N3.frac (422012447109654867024207398995385010938305681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanP2_exact : (q11EdgeS005G007082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G007082TAtanP2 := by
  have hBridge1 : q11EdgeS005G007082TAtanP1 = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_81ad459a65c6e96b
  have hBridge2 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge9 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (20542941539849030759209 : Int) * (20542941539849030759209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (422012447109654867024207398995385010938305681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G007082TAtanP1 * (q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (422012447109654867024207398995385010938305681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G007082TAtanP2 = N3.frac (422012447109654867024207398995385010938305681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab35f7a83150d7bf
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (422012447109654867024207398995385010938305681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (422012447109654867024207398995385010938305681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082TAtanP1 * (q11EdgeS005G007082TAtanDown ^ 2)) = q11EdgeS005G007082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082TAtanDown ^ 2) 1 q11EdgeS005G007082TAtanP1 q11EdgeS005G007082TAtanP2 q11EdgeS005G007082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_40b04991378a3b09 : q11EdgeS005G007082TAtanP3 = N3.frac (8669377030062271004110269724796966357053016060218791500799547766329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanP3_exact : (q11EdgeS005G007082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G007082TAtanP3 := by
  have hBridge1 : q11EdgeS005G007082TAtanP2 = N3.frac (422012447109654867024207398995385010938305681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ab35f7a83150d7bf
  have hBridge2 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge9 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (422012447109654867024207398995385010938305681 : Int) * (20542941539849030759209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8669377030062271004110269724796966357053016060218791500799547766329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G007082TAtanP2 * (q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (8669377030062271004110269724796966357053016060218791500799547766329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G007082TAtanP3 = N3.frac (8669377030062271004110269724796966357053016060218791500799547766329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40b04991378a3b09
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8669377030062271004110269724796966357053016060218791500799547766329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8669377030062271004110269724796966357053016060218791500799547766329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082TAtanP2 * (q11EdgeS005G007082TAtanDown ^ 2)) = q11EdgeS005G007082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082TAtanDown ^ 2) 2 q11EdgeS005G007082TAtanP2 q11EdgeS005G007082TAtanP3 q11EdgeS005G007082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_233304f131d5c539 : q11EdgeS005G007082TAtanP4 = N3.frac (178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanP4_exact : (q11EdgeS005G007082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G007082TAtanP4 := by
  have hBridge1 : q11EdgeS005G007082TAtanP3 = N3.frac (8669377030062271004110269724796966357053016060218791500799547766329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_40b04991378a3b09
  have hBridge2 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge9 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8669377030062271004110269724796966357053016060218791500799547766329 : Int) * (20542941539849030759209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G007082TAtanP3 * (q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G007082TAtanP4 = N3.frac (178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_233304f131d5c539
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082TAtanP3 * (q11EdgeS005G007082TAtanDown ^ 2)) = q11EdgeS005G007082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082TAtanDown ^ 2) 3 q11EdgeS005G007082TAtanP3 q11EdgeS005G007082TAtanP4 q11EdgeS005G007082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_e9e123eb3924bb2c : q11EdgeS005G007082TAtanP5 = N3.frac (3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanP5_exact : (q11EdgeS005G007082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G007082TAtanP5 := by
  have hBridge1 : q11EdgeS005G007082TAtanP4 = N3.frac (178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_233304f131d5c539
  have hBridge2 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge9 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (178094505515479246528714935233192147581488045088211490547626012131906996210901170996873761 : Int) * (20542941539849030759209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G007082TAtanP4 * (q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G007082TAtanP5 = N3.frac (3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9e123eb3924bb2c
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082TAtanP4 * (q11EdgeS005G007082TAtanDown ^ 2)) = q11EdgeS005G007082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082TAtanDown ^ 2) 4 q11EdgeS005G007082TAtanP4 q11EdgeS005G007082TAtanP5 q11EdgeS005G007082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_d53de2cbe45c3a24 : q11EdgeS005G007082TAtanP6 = N3.frac (75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanP6_exact : (q11EdgeS005G007082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G007082TAtanP6 := by
  have hBridge1 : q11EdgeS005G007082TAtanP5 = N3.frac (3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9e123eb3924bb2c
  have hBridge2 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (143328090547 : Int) * (143328090547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (20542941539849030759209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G007082TAtanDown ^ 2) = (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanDown) := pow_two q11EdgeS005G007082TAtanDown
  have hBridge9 : (q11EdgeS005G007082TAtanDown ^ 2) = N3.frac (20542941539849030759209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3658585015372810934235918381873395739400543541392212716503133687657078619998587311941340131479601039667361215049 : Int) * (20542941539849030759209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G007082TAtanP5 * (q11EdgeS005G007082TAtanDown ^ 2)) = N3.frac (75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G007082TAtanP6 = N3.frac (75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d53de2cbe45c3a24
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G007082TAtanP5 * (q11EdgeS005G007082TAtanDown ^ 2)) = q11EdgeS005G007082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G007082TAtanDown ^ 2) 5 q11EdgeS005G007082TAtanP5 q11EdgeS005G007082TAtanP6 q11EdgeS005G007082TAtanP5_exact hBridge19
def q11EdgeS005G007082TAtanSeries : QI := ⟨((20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773 : Rat) / (45045 * 2 ^ 520)), ((20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G007082TAtanShifted : QI := ⟨((11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G007082TAtanPositive : QI := ⟨((11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G007082TAtanValue : QI := ⟨((850061375421 : Rat) / 1099511627776), ((13282208991 : Rat) / 17179869184)⟩
private theorem root158SharedFracBridge_2c80f0fc452e4489 : q11EdgeS005G007082TAtanSeries.lo = N3.frac (20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_4a2a720ba5a3e87c : q11EdgeS005G007082TAtanSeries.hi = N3.frac (20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G007082TAtanSeries_exact : atser q11EdgeS005G007082TAtanRatio = q11EdgeS005G007082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G007082TAtanRatio q11EdgeS005G007082TAtanDown q11EdgeS005G007082TAtanUp q11EdgeS005G007082TAtanH0 q11EdgeS005G007082TAtanP6 q11EdgeS005G007082TAtanSeries
    q11EdgeS005G007082TAtanDown_exact q11EdgeS005G007082TAtanUp_exact q11EdgeS005G007082TAtanH0_exact q11EdgeS005G007082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G007082TAtanSeries.lo = N3.frac (20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c80f0fc452e4489
      have hBridge3 : q11EdgeS005G007082TAtanSeries.hi = N3.frac (20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a2a720ba5a3e87c
      have hBridge4 : q11EdgeS005G007082TAtanDown = N3.frac (143328090547) (1099511627776) := by simp only [q11EdgeS005G007082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G007082TAtanUp = N3.frac (35832022637) (274877906944) := by simp only [q11EdgeS005G007082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G007082TAtanH0 = N3.frac (8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_080e1504142a245a
      have hBridge7 : q11EdgeS005G007082TAtanP6 = N3.frac (75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d53de2cbe45c3a24
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (143328090547 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G007082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (143328090547 : Int) * (8897325587490634450484829051208066449537157213450682794645236626444892593747644667074130092483626811450444288851971823689773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1275236687429997625033567166301365847816054475330433669909887481937334380382352100910382587456750747746526175435954440225300504181875831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanH0) = N3.frac (1275236687429997625033567166301365847816054475330433669909887481937334380382352100910382587456750747746526175435954440225300504181875831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (143328090547 : Int) * (75158098089371322525341093556471384327996372843986401902471747735373931848616888744978509514265048252433246998352819437641693186136241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10772266688293720613217228959321928830777500874070454916314203722525017098901968526753705003229681824082076538853128864211050221124928075126213827 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanP6) = N3.frac (10772266688293720613217228959321928830777500874070454916314203722525017098901968526753705003229681824082076538853128864211050221124928075126213827) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (10772266688293720613217228959321928830777500874070454916314203722525017098901968526753705003229681824082076538853128864211050221124928075126213827 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10772266688293720613217228959321928830777500874070454916314203722525017098901968526753705003229681824082076538853128864211050221124928075126213827 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (10772266688293720613217228959321928830777500874070454916314203722525017098901968526753705003229681824082076538853128864211050221124928075126213827) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((1275236687429997625033567166301365847816054475330433669909887481937334380382352100910382587456750747746526175435954440225300504181875831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10772266688293720613217228959321928830777500874070454916314203722525017098901968526753705003229681824082076538853128864211050221124928075126213827 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanH0) - ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((1275236687429997625033567166301365847816054475330433669909887481937334380382352100910382587456750747746526175435954440225300504181875831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10772266688293720613217228959321928830777500874070454916314203722525017098901968526753705003229681824082076538853128864211050221124928075126213827 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20041665248238735141979602058111658970598974610070941436564549884174057079745042173330826169511404084759706630675926231292877794029526432719157588830353561729883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanH0) + ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (20041665248238735141979602058111658970598974610070941436564549884174057079745042173330826169511404084759706630675926231292877794029526432719157588830353561729883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((35832022637 : Int) * 1099511627776 - (143328090547 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G007082TAtanUp - q11EdgeS005G007082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((20041665248238735141979602058111658970598974610070941436564549884174057079745042173330826169511404084759706630675926231292877794029526432719157588830353561729883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanH0) + ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G007082TAtanUp - q11EdgeS005G007082TAtanDown)) = N3.frac (20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanH0) - ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G007082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanH0) + ((q11EdgeS005G007082TAtanDown * q11EdgeS005G007082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G007082TAtanUp - q11EdgeS005G007082TAtanDown)) = q11EdgeS005G007082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_5566cdc42afbc40c : q11EdgeS005G007082TAtanShifted.lo = N3.frac (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_f06468087c7d890c : q11EdgeS005G007082TAtanShifted.hi = N3.frac (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G007082TAtanShifted_exact : atanS q11EdgeS005G007082TAtanReduced = q11EdgeS005G007082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G007082TAtanReduced q11EdgeS005G007082TAtanRatio q11EdgeS005G007082TAtanIndex q11EdgeS005G007082TAtanSeries q11EdgeS005G007082TAtanShifted
    q11EdgeS005G007082TAtanIndex_exact q11EdgeS005G007082TAtanRatio_exact q11EdgeS005G007082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G007082TAtanShifted.lo = N3.frac (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5566cdc42afbc40c
      have hBridge3 : q11EdgeS005G007082TAtanShifted.hi = N3.frac (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06468087c7d890c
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
      have hBridge22 : q11EdgeS005G007082TAtanSeries.lo = N3.frac (20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c80f0fc452e4489
      have hBridge23 : q11EdgeS005G007082TAtanSeries.hi = N3.frac (20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a2a720ba5a3e87c
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (20041665248164083333829726574262063573910873643273653355507241631603999647947943804835435527621000909087324935635037440878625611000543854686761837269728899908773 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Int) * 500000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G007082TAtanSeries.lo) = N3.frac (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (20041665248379354305428585928174243017815007786313387039900893509664507804991367043305962511869723273172201626516820635405241555357851886783631129641975402707803 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G007082TAtanSeries.hi) = N3.frac (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G007082TAtanSeries.lo) = q11EdgeS005G007082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G007082TAtanSeries.hi) = q11EdgeS005G007082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G007082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_155bb92e2b4707ce : q11EdgeS005G007082TAtanPositive.lo = N3.frac (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f0d22af20a02464 : q11EdgeS005G007082TAtanPositive.hi = N3.frac (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G007082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G007082TAtanPositive_exact : atanP q11EdgeS005G007082TAtanMagnitude = q11EdgeS005G007082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G007082TAtanMagnitude q11EdgeS005G007082TAtanReduced q11EdgeS005G007082TAtanShifted q11EdgeS005G007082TAtanPositive q11EdgeS005G007082TAtanReduced_exact q11EdgeS005G007082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G007082TAtanMagnitude = N3.frac (19515053) (20000000) := by simp only [q11EdgeS005G007082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082TAtanShifted.lo = N3.frac (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5566cdc42afbc40c
  have hBridge3 : q11EdgeS005G007082TAtanShifted.hi = N3.frac (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f06468087c7d890c
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (20000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (19515053 : Int) * 1 ≤ (1 : Int) * 20000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G007082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G007082TAtanPositive.lo = N3.frac (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_155bb92e2b4707ce
  have hBridge10 : q11EdgeS005G007082TAtanPositive.hi = N3.frac (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0d22af20a02464
  have hInt11 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS005G007082TAtanShifted.lo = q11EdgeS005G007082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt17 : (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS005G007082TAtanShifted.hi = q11EdgeS005G007082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS005G007082TAtanValue_exact : atanI q11LiteralS005G007082T = q11EdgeS005G007082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G007082T q11EdgeS005G007082TAtanMagnitude q11EdgeS005G007082TAtanPositive q11EdgeS005G007082TAtanValue q11EdgeS005G007082TAtanMagnitude_exact q11EdgeS005G007082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G007082T = N3.frac (19515053) (20000000) := by simp only [q11LiteralS005G007082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G007082TAtanPositive.lo = N3.frac (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_155bb92e2b4707ce
  have hBridge3 : q11EdgeS005G007082TAtanPositive.hi = N3.frac (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0d22af20a02464
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (20000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 20000000 ≤ (19515053 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G007082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (850061375421 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10989696562907910772967074185376472382128834459649388708997732930744755924608698843833091892650996806517471851723619692244614178455031060767807614437158828151779390051355459584 rfl
  have hInt11 : (11399738263330311266309277886956669346368636180568669962770699615276234531219146285239885728738888707459672395940186462770671886680490040674419649634471262836825247777734857109 : Int) * 1099511627776 < ((850061375421 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3755291430360260280507338803983447999031029636751596635229753036844278761296157688638598238231038469368697216928974647616404953655909692240910738089185363848220609948644540415 rfl
  have hBridge12 : (rdn q11EdgeS005G007082TAtanPositive.lo) = N3.frac (850061375421) 1099511627776 := root129_rdn_cert (850061375421 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((850061375424 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4072518024108409004815857948874824503309489278146049724973087902605025904510133988156315484634987372994784305637970053122394518299824374160025059643349657457545094519718936575 rfl
  have hInt15 : (11399738263350841105992188020243381144198246433310201750941476243256274676437662639012052303273953030171503206524119416103677038479751387464925094384968138686482182377819795051 : Int) * 1099511627776 ≤ (850061375424 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10672469969159762048658555040485095877850374818254935619254398064984008781394722544315374646247047902891384763014624286738624613811116378848693292882994534542454905480281063424 rfl
  have hBridge16 : (rup q11EdgeS005G007082TAtanPositive.hi) = N3.frac (850061375424) 1099511627776 := root129_rup_cert (850061375424 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G007082TAtanValue.lo = N3.frac (850061375421) (1099511627776) := by simp only [q11EdgeS005G007082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G007082TAtanValue.hi = N3.frac (13282208991) (17179869184) := by simp only [q11EdgeS005G007082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (850061375421 : Int) * 1099511627776 = (850061375421 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G007082TAtanPositive.lo) = q11EdgeS005G007082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (850061375424 : Int) * 17179869184 = (13282208991 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G007082TAtanPositive.hi) = q11EdgeS005G007082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G007082T : QI := ⟨((850061375421 : Rat) / 549755813888), ((13282208991 : Rat) / 8589934592)⟩
theorem q11EdgeS005G007082T_exact : smul 2 (atanI q11LiteralS005G007082T) = q11EdgeS005G007082T := by
  exact q11TFromAtan082_exact q11LiteralS005G007082T q11EdgeS005G007082TAtanValue q11EdgeS005G007082T q11EdgeS005G007082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G007082TAtanValue.lo = N3.frac (850061375421) (1099511627776) := by simp only [q11EdgeS005G007082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G007082TAtanValue.hi = N3.frac (13282208991) (17179869184) := by simp only [q11EdgeS005G007082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G007082T.lo = N3.frac (850061375421) (549755813888) := by simp only [q11EdgeS005G007082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G007082T.hi = N3.frac (13282208991) (8589934592) := by simp only [q11EdgeS005G007082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (850061375421 : Int) * (549755813888 : Int) = (850061375421 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G007082TAtanValue.lo) = N3.frac (850061375421) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (850061375421 : Int) * 549755813888 = (850061375421 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G007082TAtanValue.lo) = q11EdgeS005G007082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (13282208991 : Int) * (8589934592 : Int) = (13282208991 : Int) * 1 * 17179869184 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G007082TAtanValue.hi) = N3.frac (13282208991) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (13282208991 : Int) * 8589934592 = (13282208991 : Int) * 8589934592 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G007082TAtanValue.hi) = q11EdgeS005G007082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
