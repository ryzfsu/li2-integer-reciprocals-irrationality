/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G017.Edges08_08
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

def q11EdgeS005G017082PE : List EV := [q11EdgeS005G017082P00, q11EdgeS005G017082P01, q11EdgeS005G017082P02, q11EdgeS005G017082P03, q11EdgeS005G017082P04, q11EdgeS005G017082P05, q11EdgeS005G017082P06, q11EdgeS005G017082P07, q11EdgeS005G017082P08]
def q11EdgeS005G017082FE : List EV := [q11EdgeS005G017082F00, q11EdgeS005G017082F01, q11EdgeS005G017082F02, q11EdgeS005G017082F03, q11EdgeS005G017082F04]
theorem q11EdgeS005G017082PE_exact : q11PEdges q11EdgeS005G017082X q11EdgeS005G017082Y = q11EdgeS005G017082PE := by
  change [edge (q11EdgeS005G017082X - pinnedEdge 0) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X - pinnedEdge 1) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X - pinnedEdge 2) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X - pinnedEdge 3) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X - pinnedEdge 4) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X - pinnedEdge 5) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X - pinnedEdge 6) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X - pinnedEdge 7) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X - pinnedEdge 8) q11EdgeS005G017082Y] = q11EdgeS005G017082PE
  rw [q11EdgeS005G017082P00_exact, q11EdgeS005G017082P01_exact, q11EdgeS005G017082P02_exact, q11EdgeS005G017082P03_exact, q11EdgeS005G017082P04_exact, q11EdgeS005G017082P05_exact, q11EdgeS005G017082P06_exact, q11EdgeS005G017082P07_exact, q11EdgeS005G017082P08_exact]
  rfl
theorem q11EdgeS005G017082FE_exact : q11FEdges q11EdgeS005G017082X q11EdgeS005G017082Y = q11EdgeS005G017082FE := by
  change [edge (q11EdgeS005G017082X + frequencyEdge 0) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X + frequencyEdge 1) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X + frequencyEdge 2) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X + frequencyEdge 3) q11EdgeS005G017082Y, edge (q11EdgeS005G017082X + frequencyEdge 4) q11EdgeS005G017082Y] = q11EdgeS005G017082FE
  rw [q11EdgeS005G017082F00_exact, q11EdgeS005G017082F01_exact, q11EdgeS005G017082F02_exact, q11EdgeS005G017082F03_exact, q11EdgeS005G017082F04_exact]
  rfl
def q11EdgeS005G017082W : QI := ⟨((-3010513619715018766287569084993566442394183973210411 : Rat) / 914474638117026467665674240000000000000000000000000), ((-6021027232685988763598837841322790362667137136425643 : Rat) / 1828949276234052935331348480000000000000000000000000)⟩
def q11EdgeS005G017082D : QI := ⟨((7458005307251274053587410485544825751958257667 : Rat) / 2497125411818226941039067791360000000000000000), ((7458005328592182769267382400992348192018682243 : Rat) / 2497125411818226941039067791360000000000000000)⟩
theorem q11EdgeS005G017082WCore_exact : q11WIcore q11EdgeS005G017082X q11EdgeS005G017082PE q11EdgeS005G017082FE q11EdgeS005G017082E0 q11EdgeS005G017082E2 q11LiteralS005G017082FS48 = q11EdgeS005G017082W := by
  exact q11WICore082_exact q11EdgeS005G017082X q11EdgeS005G017082PE q11EdgeS005G017082FE q11EdgeS005G017082E0 q11EdgeS005G017082E2 q11LiteralS005G017082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G017082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G017082X = (Li2Lean.P0.Q11Data.N3.frac (2513504851553949835681) (4542244663422437845000)) := by unfold q11EdgeS005G017082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G017082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1533454259) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (12267634075) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G017082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5395103909) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (674387989) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G017082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1345959663) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (672979833) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G017082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-458888733) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-1835554929) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G017082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-6179372029) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-3089686013) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G017082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3404131511) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-13616526041) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G017082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25832372207) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-25832372203) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G017082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-44178762855) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-44178762437) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G017082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-17412833563) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-34825667121) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G017082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (186368676387) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (23296084549) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G017082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (431783215405) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (863566430841) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G017082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1971679713011) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (492919928259) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G017082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3406652835839) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3406652835847) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G017082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (637314686543) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (39832167909) (8589934592))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G017082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20535713633) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (41071427933) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G017082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-196727272343) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-196727272339) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G017082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-255435218265) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-31929402273) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G017082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0032 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0033 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((1533454259 : Int) * (549755813888) - (-34825667121) * (137438953472)) * (549755813888) = (40959484157) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (1533454259) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-34825667121) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (40959484157) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((12267634075 : Int) * (274877906944) - (-17412833563) * (1099511627776)) * (1099511627776) = (81918968327) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (12267634075) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-17412833563) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (81918968327) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (40959484157) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (81918968327) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((20535713633 : Int) * (549755813888) - (-196727272339) * (549755813888)) * (137438953472) = (54315746493) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (20535713633) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-196727272339) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (54315746493) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((41071427933 : Int) * (549755813888) - (-196727272343) * (1099511627776)) * (1099511627776) = (434525972619) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (41071427933) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-196727272343) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (434525972619) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082E0.g q11EdgeS005G017082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (54315746493) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (434525972619) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((40959484157 : Int) * (137438953472) + (54315746493) * (549755813888)) * (549755813888) = (258222470129) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (40959484157) (549755813888)) + (Li2Lean.P0.Q11Data.N3.frac (54315746493) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (258222470129) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((81918968327 : Int) * (1099511627776) + (434525972619) * (1099511627776)) * (549755813888) = (258222470473) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (81918968327) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (434525972619) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (258222470473) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082E0.g q11EdgeS005G017082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (258222470129) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (258222470473) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (2381444370096423092879360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((2513504851553949835681 : Int) * (1257187716482548928405104471)) * (2381444370096423092879360000000000000000000000000) = (3159947424692918317356761375214339076112088429751) * (4542244663422437845000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (2513504851553949835681) (4542244663422437845000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3159947424692918317356761375214339076112088429751) (2381444370096423092879360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (4542244663422437845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (297680546262052886609920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((2513504851553949835681 : Int) * (157148464642155793327314923)) * (297680546262052886609920000000000000000000000000) = (394993428292312931792003129944459770844789167563) * (4542244663422437845000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (2513504851553949835681) (4542244663422437845000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (394993428292312931792003129944459770844789167563) (297680546262052886609920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (4542244663422437845000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (4542244663422437845000) ≤ (2513504851553949835681) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2513504851553949835681) (4542244663422437845000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3159947424692918317356761375214339076112088429751) (2381444370096423092879360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (394993428292312931792003129944459770844789167563) (297680546262052886609920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((186368676387 : Int) * (1099511627776) - (41071427933) * (1099511627776)) * (549755813888) = (72648624227) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (186368676387) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (41071427933) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (72648624227) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((23296084549 : Int) * (549755813888) - (20535713633) * (137438953472)) * (549755813888) = (72648624563) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (23296084549) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (20535713633) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (72648624563) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (72648624227) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (72648624563) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (2381444370096423092879360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (2381444370096423092879360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((3159947424692918317356761375214339076112088429751 : Int) * (549755813888) + (72648624227) * (2381444370096423092879360000000000000000000000000)) * (2381444370096423092879360000000000000000000000000) = (3474648338789819999983169638244391261170682179751) * (2381444370096423092879360000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (3159947424692918317356761375214339076112088429751) (2381444370096423092879360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (72648624227) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (3474648338789819999983169638244391261170682179751) (2381444370096423092879360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (297680546262052886609920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (297680546262052886609920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((394993428292312931792003129944459770844789167563 : Int) * (549755813888) + (72648624563) * (297680546262052886609920000000000000000000000000)) * (297680546262052886609920000000000000000000000000) = (434331042736362169242556044889942978547425886313) * (297680546262052886609920000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (394993428292312931792003129944459770844789167563) (297680546262052886609920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (72648624563) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (434331042736362169242556044889942978547425886313) (297680546262052886609920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3474648338789819999983169638244391261170682179751) (2381444370096423092879360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (434331042736362169242556044889942978547425886313) (297680546262052886609920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (2381444370096423092879360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (2381444370096423092879360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((3474648338789819999983169638244391261170682179751 : Int) * (2000000000000000000000) + (1693147180559945309417) * (2381444370096423092879360000000000000000000000000)) * (2381444370096423092879360000000000000000000000000) = (5490716249234376846217460015780429943497148739751) * (2381444370096423092879360000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (3474648338789819999983169638244391261170682179751) (2381444370096423092879360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5490716249234376846217460015780429943497148739751) (2381444370096423092879360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (297680546262052886609920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (297680546262052886609920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((434331042736362169242556044889942978547425886313 : Int) * (1000000000000000000000) + (846573590279972654709) * (297680546262052886609920000000000000000000000000)) * (297680546262052886609920000000000000000000000000) = (686339531541931775021991182355078840281539166313) * (297680546262052886609920000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (434331042736362169242556044889942978547425886313) (297680546262052886609920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (686339531541931775021991182355078840281539166313) (297680546262052886609920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5490716249234376846217460015780429943497148739751) (2381444370096423092879360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (686339531541931775021991182355078840281539166313) (297680546262052886609920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0166 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0167 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((1533454259 : Int) * (137438953472) - (674387989) * (137438953472)) * (68719476736) = (429533135) * (137438953472) * (137438953472) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (1533454259) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (674387989) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (429533135) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((12267634075 : Int) * (1099511627776) - (5395103909) * (1099511627776)) * (549755813888) = (3436265083) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (12267634075) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (5395103909) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3436265083) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (429533135) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (3436265083) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (1288490188800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (429533135)) * (1288490188800000000000) = (601346389) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (429533135) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (3436265083)) * (51539607552000000000000) = (24053855581) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (3436265083) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)), (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((5395103909 : Int) * (549755813888) - (672979833) * (1099511627776)) * (1099511627776) = (4049144243) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (5395103909) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (672979833) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (4049144243) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((674387989 : Int) * (1099511627776) - (1345959663) * (137438953472)) * (1099511627776) = (4049144249) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (674387989) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (1345959663) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4049144249) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4049144243) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4049144249) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (4049144243)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4049144243) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (4049144249)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (4049144249) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0272 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((1345959663 : Int) * (1099511627776) - (-1835554929) * (1099511627776)) * (34359738368) = (99422331) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (1345959663) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-1835554929) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (99422331) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((672979833 : Int) * (274877906944) - (-458888733) * (549755813888)) * (549755813888) = (1590757299) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (672979833) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-458888733) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1590757299) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (99422331) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (1590757299) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (171798691840000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (99422331)) * (171798691840000000000) = (142773988622978581) * (15000000000) * (34359738368) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (99422331) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (142773988622978581) (171798691840000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (1590757299)) * (2748779069440000000000) = (2284383822275763549) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1590757299) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2284383822275763549) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (142773988622978581) (171798691840000000000)), (Li2Lean.P0.Q11Data.N3.frac (2284383822275763549) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((-458888733 : Int) * (549755813888) - (-3089686013) * (274877906944)) * (549755813888) = (2171908547) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (-458888733) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-3089686013) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (2171908547) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((-1835554929 : Int) * (1099511627776) - (-6179372029) * (1099511627776)) * (274877906944) = (1085954275) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (-1835554929) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-6179372029) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1085954275) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2171908547) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1085954275) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (2171908547)) * (206158430208000000000000) = (449452874992317919363) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (2171908547) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (449452874992317919363) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (1085954275)) * (4123168604160000000000) = (8989057512262706459) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1085954275) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (8989057512262706459) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (449452874992317919363) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8989057512262706459) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0376 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((-6179372029 : Int) * (1099511627776) - (-13616526041) * (1099511627776)) * (274877906944) = (1859288503) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (-6179372029) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-13616526041) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1859288503) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((-3089686013 : Int) * (274877906944) - (-3404131511) * (549755813888)) * (549755813888) = (3718577009) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (-3089686013) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-3404131511) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (3718577009) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1859288503) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (3718577009) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (1859288503)) * (2061584302080000000000) = (9700063997321226011) * (7500000000) * (274877906944) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1859288503) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (9700063997321226011) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (3718577009)) * (4123168604160000000000) = (19400128010293703533) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (3718577009) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19400128010293703533) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9700063997321226011) (2061584302080000000000)), (Li2Lean.P0.Q11Data.N3.frac (19400128010293703533) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0426 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0427 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((-3404131511 : Int) * (1099511627776) - (-25832372203) * (274877906944)) * (1099511627776) = (12215846159) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (-3404131511) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-25832372203) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12215846159) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((-13616526041 : Int) * (1099511627776) - (-25832372207) * (1099511627776)) * (549755813888) = (6107923083) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (-13616526041) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-25832372207) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (6107923083) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12215846159) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6107923083) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (12215846159)) * (103079215104000000000000) = (982333622824597769429) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12215846159) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (982333622824597769429) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (6107923083)) * (17179869184000000000000) = (163722270564583446691) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (6107923083) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (163722270564583446691) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (982333622824597769429) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (163722270564583446691) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((-25832372207 : Int) * (1099511627776) - (-44178762437) * (1099511627776)) * (549755813888) = (9173195115) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-25832372207) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-44178762437) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9173195115) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-25832372203 : Int) * (1099511627776) - (-44178762855) * (1099511627776)) * (274877906944) = (4586597663) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-25832372203) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-44178762855) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4586597663) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9173195115) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (4586597663) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (9173195115)) * (3435973836800000000000) = (57332469468138453659) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9173195115) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (57332469468138453659) (3435973836800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (4586597663)) * (25769803776000000000000) = (429993530901663402337) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4586597663) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (429993530901663402337) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57332469468138453659) (3435973836800000000000)), (Li2Lean.P0.Q11Data.N3.frac (429993530901663402337) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0533 : ((-44178762855 : Int) * (549755813888) - (-34825667121) * (1099511627776)) * (1099511627776) = (25472571387) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-44178762855) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-34825667121) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (25472571387) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-44178762437 : Int) * (274877906944) - (-17412833563) * (1099511627776)) * (1099511627776) = (25472571815) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-44178762437) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-17412833563) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (25472571815) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25472571387) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (25472571815) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (25472571387)) * (34359738368000000000000) = (796017855835259142871) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (25472571387) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (796017855835259142871) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (25472571815)) * (20615843020800000000000) = (477610721526155485637) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (25472571815) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (477610721526155485637) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (796017855835259142871) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (477610721526155485637) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((431783215405 : Int) * (137438953472) - (23296084549) * (549755813888)) * (549755813888) = (338598877209) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (431783215405) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (23296084549) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (338598877209) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((863566430841 : Int) * (1099511627776) - (186368676387) * (1099511627776)) * (549755813888) = (338598877227) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (863566430841) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (186368676387) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (338598877227) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (338598877209) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (338598877227) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (338598877209)) * (34359738368000000000000) = (16468223748787500710773) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (338598877209) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (16468223748787500710773) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (338598877227)) * (34359738368000000000000) = (16468223749662955555519) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (338598877227) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (16468223749662955555519) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16468223748787500710773) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (16468223749662955555519) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((1971679713011 : Int) * (1099511627776) - (863566430841) * (1099511627776)) * (549755813888) = (554056641085) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1971679713011) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (863566430841) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (554056641085) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((492919928259 : Int) * (549755813888) - (431783215405) * (274877906944)) * (549755813888) = (554056641113) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (492919928259) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (431783215405) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (554056641113) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (554056641085) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (554056641113) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (32985348833280000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (554056641085)) * (32985348833280000000000) = (7225770416848864833077) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (554056641085) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (7225770416848864833077) (32985348833280000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (554056641113)) * (164926744166400000000000) = (36128852086070144457653) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (554056641113) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (36128852086070144457653) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (7225770416848864833077) (32985348833280000000000)), (Li2Lean.P0.Q11Data.N3.frac (36128852086070144457653) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0663 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((3406652835839 : Int) * (274877906944) - (492919928259) * (1099511627776)) * (1099511627776) = (1434973122803) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (3406652835839) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (492919928259) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1434973122803) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((3406652835847 : Int) * (1099511627776) - (1971679713011) * (1099511627776)) * (274877906944) = (358743280709) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (3406652835847) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1971679713011) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (358743280709) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F03.g q11EdgeS005G017082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1434973122803) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (358743280709) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1434973122803)) * (549755813888000000000000) = (3198811361142915264967) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1434973122803) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3198811361142915264967) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (358743280709)) * (137438953472000000000000) = (799702840304119539601) * (500000000000) * (274877906944) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (358743280709) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (799702840304119539601) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F03.g q11EdgeS005G017082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3198811361142915264967) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (799702840304119539601) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((637314686543 : Int) * (1099511627776) - (3406652835847) * (137438953472)) * (1099511627776) = (1691864656497) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (637314686543) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (3406652835847) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1691864656497) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((39832167909 : Int) * (1099511627776) - (3406652835839) * (8589934592)) * (1099511627776) = (1691864656513) * (8589934592) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (39832167909) (8589934592)) - (Li2Lean.P0.Q11Data.N3.frac (3406652835839) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1691864656513) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F04.g q11EdgeS005G017082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1691864656497) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1691864656513) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1691864656497)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1691864656497) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1691864656513)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1691864656513) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F04.g q11EdgeS005G017082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (297680546262052886609920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (297680546262052886609920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((258222470129 : Int) * (297680546262052886609920000000000000000000000000) - (686339531541931775021991182355078840281539166313) * (549755813888)) * (297680546262052886609920000000000000000000000000) = (-546517807017527950771427604702505254771285260063) * (549755813888) * (297680546262052886609920000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (258222470129) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (686339531541931775021991182355078840281539166313) (297680546262052886609920000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-546517807017527950771427604702505254771285260063) (297680546262052886609920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (2381444370096423092879360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (2381444370096423092879360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((258222470473 : Int) * (2381444370096423092879360000000000000000000000000) - (5490716249234376846217460015780429943497148739751) * (549755813888)) * (2381444370096423092879360000000000000000000000000) = (-4372142451548999458640221693822841747696367489751) * (549755813888) * (2381444370096423092879360000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (258222470473) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (5490716249234376846217460015780429943497148739751) (2381444370096423092879360000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-4372142451548999458640221693822841747696367489751) (2381444370096423092879360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082E0.g q11EdgeS005G017082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-546517807017527950771427604702505254771285260063) (297680546262052886609920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-4372142451548999458640221693822841747696367489751) (2381444370096423092879360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (1288490188800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (1288490188800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (1288490188800000000000) + (601346389) * (1)) * (1288490188800000000000) = (601346389) * (1) * (1288490188800000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (51539607552000000000000) + (24053855581) * (1)) * (51539607552000000000000) = (24053855581) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)), (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (1288490188800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (1288490188800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((601346389 : Int) * (1) + (0) * (1288490188800000000000)) * (1288490188800000000000) = (601346389) * (1288490188800000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((24053855581 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (24053855581) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)), (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (1288490188800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (171798691840000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (2576980377600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((601346389 : Int) * (171798691840000000000) + (142773988622978581) * (1288490188800000000000)) * (2576980377600000000000) = (2141609830547371493) * (1288490188800000000000) * (171798691840000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (601346389) (1288490188800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (142773988622978581) (171798691840000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2141609830547371493) (2576980377600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((24053855581 : Int) * (2748779069440000000000) + (2284383822275763549) * (51539607552000000000000)) * (206158430208000000000000) = (171328786766897688499) * (51539607552000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (24053855581) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2284383822275763549) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (171328786766897688499) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2141609830547371493) (2576980377600000000000)), (Li2Lean.P0.Q11Data.N3.frac (171328786766897688499) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (2576980377600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((2141609830547371493 : Int) * (206158430208000000000000) + (449452874992317919363) * (2576980377600000000000)) * (206158430208000000000000) = (620781661436107638803) * (2576980377600000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (2141609830547371493) (2576980377600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (449452874992317919363) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (620781661436107638803) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((171328786766897688499 : Int) * (4123168604160000000000) + (8989057512262706459) * (206158430208000000000000)) * (206158430208000000000000) = (620781662380033011449) * (206158430208000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (171328786766897688499) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (8989057512262706459) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (620781662380033011449) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (620781661436107638803) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (620781662380033011449) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((620781661436107638803 : Int) * (2061584302080000000000) + (9700063997321226011) * (206158430208000000000000)) * (206158430208000000000000) = (1590788061168230239903) * (206158430208000000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (620781661436107638803) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (9700063997321226011) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1590788061168230239903) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((620781662380033011449 : Int) * (4123168604160000000000) + (19400128010293703533) * (206158430208000000000000)) * (206158430208000000000000) = (1590788062894718188099) * (206158430208000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (620781662380033011449) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (19400128010293703533) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1590788062894718188099) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1590788061168230239903) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1590788062894718188099) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((1590788061168230239903 : Int) * (103079215104000000000000) + (982333622824597769429) * (206158430208000000000000)) * (206158430208000000000000) = (3555455306817425778761) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (1590788061168230239903) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (982333622824597769429) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3555455306817425778761) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((1590788062894718188099 : Int) * (17179869184000000000000) + (163722270564583446691) * (206158430208000000000000)) * (206158430208000000000000) = (3555455309669719548391) * (206158430208000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (1590788062894718188099) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (163722270564583446691) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3555455309669719548391) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3555455306817425778761) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3555455309669719548391) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((3555455306817425778761 : Int) * (3435973836800000000000) + (57332469468138453659) * (206158430208000000000000)) * (206158430208000000000000) = (6995403474905732998301) * (206158430208000000000000) * (3435973836800000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (3555455306817425778761) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (57332469468138453659) (3435973836800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6995403474905732998301) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((3555455309669719548391 : Int) * (25769803776000000000000) + (429993530901663402337) * (206158430208000000000000)) * (68719476736000000000000) = (2331801185627675589029) * (206158430208000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (3555455309669719548391) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (429993530901663402337) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2331801185627675589029) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6995403474905732998301) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2331801185627675589029) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((6995403474905732998301 : Int) * (34359738368000000000000) + (796017855835259142871) * (206158430208000000000000)) * (206158430208000000000000) = (11771510609917287855527) * (206158430208000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (6995403474905732998301) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (796017855835259142871) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11771510609917287855527) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((2331801185627675589029 : Int) * (20615843020800000000000) + (477610721526155485637) * (68719476736000000000000)) * (206158430208000000000000) = (11771510772144581623457) * (68719476736000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (2331801185627675589029) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (477610721526155485637) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11771510772144581623457) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11771510609917287855527) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (11771510772144581623457) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (11771510609917287855527)) * (103079215104000000000000) = (11771510609917287855527) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11771510609917287855527) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11771510609917287855527) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (11771510772144581623457)) * (103079215104000000000000) = (11771510772144581623457) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (11771510772144581623457) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (11771510772144581623457) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (11771510609917287855527) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (11771510772144581623457) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (297680546262052886609920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (114309329764628308458209280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-546517807017527950771427604702505254771285260063 : Int) * (103079215104000000000000) - (11771510772144581623457) * (297680546262052886609920000000000000000000000000)) * (114309329764628308458209280000000000000000000000000) = (-222916812988772106774571578367244141008483354317317) * (297680546262052886609920000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-546517807017527950771427604702505254771285260063) (297680546262052886609920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (11771510772144581623457) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-222916812988772106774571578367244141008483354317317) (114309329764628308458209280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (2381444370096423092879360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (114309329764628308458209280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-4372142451548999458640221693822841747696367489751 : Int) * (103079215104000000000000) - (11771510609917287855527) * (2381444370096423092879360000000000000000000000000)) * (114309329764628308458209280000000000000000000000000) = (-222916812588491966008785896555531193249609965679923) * (2381444370096423092879360000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-4372142451548999458640221693822841747696367489751) (2381444370096423092879360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (11771510609917287855527) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-222916812588491966008785896555531193249609965679923) (114309329764628308458209280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082E0.g q11EdgeS005G017082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-222916812988772106774571578367244141008483354317317) (114309329764628308458209280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-222916812588491966008785896555531193249609965679923) (114309329764628308458209280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (34359738368000000000000) + (16468223748787500710773) * (1)) * (34359738368000000000000) = (16468223748787500710773) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (16468223748787500710773) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16468223748787500710773) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (34359738368000000000000) + (16468223749662955555519) * (1)) * (34359738368000000000000) = (16468223749662955555519) * (1) * (34359738368000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (16468223749662955555519) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16468223749662955555519) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16468223748787500710773) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (16468223749662955555519) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (32985348833280000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((16468223748787500710773 : Int) * (32985348833280000000000) + (7225770416848864833077) * (34359738368000000000000)) * (824633720832000000000000) = (575881630392121637885477) * (34359738368000000000000) * (32985348833280000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (16468223748787500710773) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (7225770416848864833077) (32985348833280000000000)) = (Li2Lean.P0.Q11Data.N3.frac (575881630392121637885477) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((16468223749662955555519 : Int) * (164926744166400000000000) + (36128852086070144457653) * (34359738368000000000000)) * (824633720832000000000000) = (575881630422261655620721) * (34359738368000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (16468223749662955555519) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (36128852086070144457653) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (575881630422261655620721) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (575881630392121637885477) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (575881630422261655620721) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((575881630392121637885477 : Int) * (549755813888000000000000) + (3198811361142915264967) * (824633720832000000000000)) * (329853488332800000000000) = (232271938973534404313171) * (824633720832000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (575881630392121637885477) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3198811361142915264967) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (232271938973534404313171) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((575881630422261655620721 : Int) * (137438953472000000000000) + (799702840304119539601) * (824633720832000000000000)) * (824633720832000000000000) = (580679847464086372858327) * (824633720832000000000000) * (137438953472000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (575881630422261655620721) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (799702840304119539601) (137438953472000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (580679847464086372858327) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F03.g q11EdgeS005G017082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (232271938973534404313171) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (580679847464086372858327) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((232271938973534404313171 : Int) * (1) + (0) * (329853488332800000000000)) * (329853488332800000000000) = (232271938973534404313171) * (329853488332800000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (232271938973534404313171) (329853488332800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (232271938973534404313171) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((580679847464086372858327 : Int) * (1) + (0) * (824633720832000000000000)) * (824633720832000000000000) = (580679847464086372858327) * (824633720832000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (580679847464086372858327) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (580679847464086372858327) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F03.g q11EdgeS005G017082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F04.g q11EdgeS005G017082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (232271938973534404313171) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (580679847464086372858327) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (114309329764628308458209280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (914474638117026467665674240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-222916812988772106774571578367244141008483354317317 : Int) * (824633720832000000000000) - (580679847464086372858327) * (114309329764628308458209280000000000000000000000000)) * (914474638117026467665674240000000000000000000000000) = (-2427277359940621569695698904550975381042797254460411) * (114309329764628308458209280000000000000000000000000) * (824633720832000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-222916812988772106774571578367244141008483354317317) (114309329764628308458209280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (580679847464086372858327) (824633720832000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2427277359940621569695698904550975381042797254460411) (914474638117026467665674240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (114309329764628308458209280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (609649758744684311777116160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-222916812588491966008785896555531193249609965679923 : Int) * (329853488332800000000000) - (232271938973534404313171) * (114309329764628308458209280000000000000000000000000)) * (609649758744684311777116160000000000000000000000000) = (-1618184904469889607935666928906431526089592587141881) * (114309329764628308458209280000000000000000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-222916812588491966008785896555531193249609965679923) (114309329764628308458209280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (232271938973534404313171) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1618184904469889607935666928906431526089592587141881) (609649758744684311777116160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082E0.g q11EdgeS005G017082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F03.g q11EdgeS005G017082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F04.g q11EdgeS005G017082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2427277359940621569695698904550975381042797254460411) (914474638117026467665674240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1618184904469889607935666928906431526089592587141881) (609649758744684311777116160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (137438953472) - (-31929402273) * (51539607552000000000000)) * (51539607552000000000000) = (16435539422800458314171) * (51539607552000000000000) * (137438953472) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-31929402273) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (16435539422800458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-255435218265) * (103079215104000000000000)) * (103079215104000000000000) = (32871078853279219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-255435218265) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (32871078853279219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G017082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16435539422800458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (32871078853279219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (16435539422800458314171)) * (25769803776000000000000) = (16435539422800458314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (16435539422800458314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16435539422800458314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (32871078853279219454039)) * (51539607552000000000000) = (32871078853279219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (32871078853279219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (32871078853279219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G017082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16435539422800458314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (32871078853279219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (914474638117026467665674240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (914474638117026467665674240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-2427277359940621569695698904550975381042797254460411 : Int) * (51539607552000000000000) - (32871078853279219454039) * (914474638117026467665674240000000000000000000000000)) * (914474638117026467665674240000000000000000000000000) = (-3010513619715018766287569084993566442394183973210411) * (914474638117026467665674240000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-2427277359940621569695698904550975381042797254460411) (914474638117026467665674240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (32871078853279219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3010513619715018766287569084993566442394183973210411) (914474638117026467665674240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (609649758744684311777116160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (1828949276234052935331348480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-1618184904469889607935666928906431526089592587141881 : Int) * (25769803776000000000000) - (16435539422800458314171) * (609649758744684311777116160000000000000000000000000)) * (1828949276234052935331348480000000000000000000000000) = (-6021027232685988763598837841322790362667137136425643) * (609649758744684311777116160000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-1618184904469889607935666928906431526089592587141881) (609649758744684311777116160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (16435539422800458314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6021027232685988763598837841322790362667137136425643) (1828949276234052935331348480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082E0.g q11EdgeS005G017082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F03.g q11EdgeS005G017082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F04.g q11EdgeS005G017082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G017082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3010513619715018766287569084993566442394183973210411) (914474638117026467665674240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6021027232685988763598837841322790362667137136425643) (1828949276234052935331348480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G017082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3010513619715018766287569084993566442394183973210411) (914474638117026467665674240000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6021027232685988763598837841322790362667137136425643) (1828949276234052935331348480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G017082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082E0.g q11EdgeS005G017082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F03.g q11EdgeS005G017082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F04.g q11EdgeS005G017082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G017082FS48.v))) q11EdgeS005G017082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082E0.g q11EdgeS005G017082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G017082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F00.g q11EdgeS005G017082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P00.g q11EdgeS005G017082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P01.g q11EdgeS005G017082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P02.g q11EdgeS005G017082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P03.g q11EdgeS005G017082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P04.g q11EdgeS005G017082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P05.g q11EdgeS005G017082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P06.g q11EdgeS005G017082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082P07.g q11EdgeS005G017082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F01.g q11EdgeS005G017082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F02.g q11EdgeS005G017082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F03.g q11EdgeS005G017082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G017082F04.g q11EdgeS005G017082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G017082FS48.v))) = q11EdgeS005G017082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G017082DCore_exact : q11DIcore q11EdgeS005G017082Xp q11EdgeS005G017082Yp q11EdgeS005G017082PE q11EdgeS005G017082FE q11EdgeS005G017082E0 q11EdgeS005G017082E2 q11LiteralS005G017082FS48 = q11EdgeS005G017082D := by
  refine q11DICore082_exact q11EdgeS005G017082Xp q11EdgeS005G017082Yp q11EdgeS005G017082PE q11EdgeS005G017082FE q11EdgeS005G017082E0 q11EdgeS005G017082E2 q11LiteralS005G017082FS48 q11EdgeGlobals082L11 q11EdgeS005G017082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G017082Xp = N3.frac (-1037274825912900000) (908448932684487569) := by simp only [q11EdgeS005G017082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G017082Yp = N3.frac (-93534805584747653301) (181689786536897513800) := by simp only [q11EdgeS005G017082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G017082FS48.c0 = N3.frac (-9205348969687442713674076309011373373839109323129705831169563105636800998628019004498189927018043902240231648763427846189858106427329710911937369707327791714979951293678021372401312497249332898855142540635597306657066238623438172623715527570570768502399281744711543780014242549590058087052612982213256041042498485317013527137182352090332600033801401158453878376651528960771374857218323102888432016771907124511086686782590824022431960975135839408740220749974400564716597633724108628319754548964573244402842806470857775104211387563446362932720167628684396949051441164265669815262127116185897155827892104285110344912071907479638377177203846796948312605072792786480017484519189894559676506924269721318244554847125039452597477711960928127452978987369702651118808217373475297097632588784669882736960190071336792610903423728366600824520315174525787687247000523265404159) (9963797959183032827599124576674482784846695333293768376622763898455183960953831528787845132460198575120887570647647650484094176452774259281204064188675834985250962876575200562131577838100896902143442503679431135298913270578567130188412638938888652888406403587592627314079490819470997696575412421353351551974631877110560099856158628326384114972629570852542299555985221272597988756073477626546650672398596049487763306669670191317612398249647904094970937357925323091339298011348287911196035257875794780039597473760353243680741457459799605777178091706395603913337374539129672040693499063988515881493357922931467972115812920913539688305590814113570017257240790022617892692300987473030426215937243496262407865560476715695146422903749480703640573502053904902570885671149832724594581804242320260486482157238540946658970210727538045993444379330034212440752999476734595841) := by simp only [q11LiteralS005G017082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G017082FS48.c1 = N3.frac (6853952871733101127228819636284362946745352004701711729984408531747830253825531810187238367188913422306637128343625322290208229561252980863344263936695402995986403229109143663526728341018644449201938843197397869059342995912722594242899600097551931801295196841603436623162582352707703296143917848619076373399865376129791395758197771952252749348356926147181642916351671545922097811598485254438484134271965833295147397588703711051626234362231883047368177610966696215763589642309505800646833570726380820018744571313169116376618736950763029951837588452125237279348944383741178780940150162326710415825649823053782310630656060694017722296027197506770074262693959496600250423537603287283147361178521236088246440103553459542893164484118153716747957677942551637938676486589514597790162483377883915109870829550385869317933862303222537226296042552826897264383729409045627540003572622596399471) (9051601621503701607841720212025406885562436984992172450368219909403360410106589678516324229540411559542656396388690270749508733434361620288317415827429066075986152595295971202650437608958505871530277350538781133864652634521389564430131059065308089179546146098379618210253698030589502806205914550971489885476456113667736491869454686504627865850151744290442098006828784565621427259610642901296268337488393243298908131939733163124444691266608725213276123593757963535859711014369477082908873077298272412679838115679684726717270806345773717136473614770052131616736147130683528950009634354924929161220954249822111042775065894150618166875724905143794794345890395986580276470632613077275837431087039736784283274534530799768092935077806474653210290541655715321356779015968096133858880409464960719598366198200247521400695101840804072456421663860835388959592142410836679580496427377403600529) := by simp only [q11LiteralS005G017082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G017082FS48.s0 = N3.frac (-3812980476962124021590074415924737268649419547848438993675118489019553697964451350678464833320539167198842022362065661073077440284187068906549557338125074493913303896428220176078057150232661613616555785683686741357098132524841360320757905775890536604086449151916163659217020399871762885046560538419795895209352062340751586485315139673183432982936284837185756277974891181836956747200301877172093977452563220630302625888437668178872741826737986072904679637795425419403968136633771692465869943776277842741576175426540618652830905178785052033862817398737626218769365685982763843874814591526276655580421383934978913007043790385961849428612000489716219802876491259936736429358033714930182165921312715114876923416653806493764689575730277274200414343881842531372636192480024581265540986624903758305901417804288631395523797383757958836446846753038694146131059536000000000) (9963797959183032827599124576674482784846695333293768376622763898455183960953831528787845132460198575120887570647647650484094176452774259281204064188675834985250962876575200562131577838100896902143442503679431135298913270578567130188412638938888652888406403587592627314079490819470997696575412421353351551974631877110560099856158628326384114972629570852542299555985221272597988756073477626546650672398596049487763306669670191317612398249647904094970937357925323091339298011348287911196035257875794780039597473760353243680741457459799605777178091706395603913337374539129672040693499063988515881493357922931467972115812920913539688305590814113570017257240790022617892692300987473030426215937243496262407865560476715695146422903749480703640573502053904902570885671149832724594581804242320260486482157238540946658970210727538045993444379330034212440752999476734595841) := by simp only [q11LiteralS005G017082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G017082FS48.s1 = N3.frac (-5912260307739335019509645425107577494749673640644275867884231619324131268547592623203423212184858170430036168203643377006903588016509707347711638951838293650004285813689982968716155522370246877813018444788242297467898695435410086919867928058151528061238020261897377674976912744369126608545043103952532119570067562026910212954390731641726427126975219478193258628450515049948667286942351410883010444910162882749722534577858686984146575678914033462947668819033515341426133997175669955599401511182171328447607187413584358382068627969433074059276752734209167215244703842893328595884667881963200576564141644152512348640852286993380391734237795677297806522497546548496171572129093708975314386867602537609746419198980083337855084928511023338818524110838831753790170217758045449429676213554687853155699675136394618647071654706266059426807984805299668967473558406836617349784281433000000000) (9051601621503701607841720212025406885562436984992172450368219909403360410106589678516324229540411559542656396388690270749508733434361620288317415827429066075986152595295971202650437608958505871530277350538781133864652634521389564430131059065308089179546146098379618210253698030589502806205914550971489885476456113667736491869454686504627865850151744290442098006828784565621427259610642901296268337488393243298908131939733163124444691266608725213276123593757963535859711014369477082908873077298272412679838115679684726717270806345773717136473614770052131616736147130683528950009634354924929161220954249822111042775065894150618166875724905143794794345890395986580276470632613077275837431087039736784283274534530799768092935077806474653210290541655715321356779015968096133858880409464960719598366198200247521400695101840804072456421663860835388959592142410836679580496427377403600529) := by simp only [q11LiteralS005G017082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G017082FS48.v.lo = N3.frac (-255435218265) (1099511627776) := by simp only [q11LiteralS005G017082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G017082FS48.v.hi = N3.frac (-31929402273) (137438953472) := by simp only [q11LiteralS005G017082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G017082FS48.d.lo = N3.frac (91783034067) (549755813888) := by simp only [q11LiteralS005G017082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G017082FS48.d.hi = N3.frac (45891517243) (274877906944) := by simp only [q11LiteralS005G017082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G017082P00.g.lo = N3.frac (1533454259) (137438953472) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G017082P00.g.hi = N3.frac (12267634075) (1099511627776) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G017082P00.l.lo = N3.frac (71082345595) (1099511627776) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G017082P00.l.hi = N3.frac (17770586399) (274877906944) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G017082P00.a.lo = N3.frac (39630459833) (137438953472) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G017082P00.a.hi = N3.frac (158521839333) (549755813888) := by simp only [q11EdgeS005G017082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G017082PE.getD 0 dflt).g.lo = q11EdgeS005G017082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G017082PE.getD 0 dflt).g.lo = N3.frac (1533454259) (137438953472) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G017082PE.getD 0 dflt).g.hi = q11EdgeS005G017082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G017082PE.getD 0 dflt).g.hi = N3.frac (12267634075) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G017082PE.getD 0 dflt).l.lo = q11EdgeS005G017082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G017082PE.getD 0 dflt).l.lo = N3.frac (71082345595) (1099511627776) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G017082PE.getD 0 dflt).l.hi = q11EdgeS005G017082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G017082PE.getD 0 dflt).l.hi = N3.frac (17770586399) (274877906944) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G017082PE.getD 0 dflt).a.lo = q11EdgeS005G017082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G017082PE.getD 0 dflt).a.lo = N3.frac (39630459833) (137438953472) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G017082PE.getD 0 dflt).a.hi = q11EdgeS005G017082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G017082PE.getD 0 dflt).a.hi = N3.frac (158521839333) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (908448932684487569 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-1037274825912900000 : Int) * 1 < (0 : Int) * 908448932684487569 := by decide +kernel
  have hBridge38 : q11EdgeS005G017082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-1037274825912900000 : Int) * (17770586399 : Int) * (7803516911931959190747086848 : Int) = (-576030684793527296832721875 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge43 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) = N3.frac (-576030684793527296832721875) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-1037274825912900000 : Int) * (71082345595 : Int) * (31214067647727836762988347392 : Int) = (-2304122739141694349021109375 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge48 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) = N3.frac (-2304122739141694349021109375) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (181689786536897513800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-93534805584747653301 : Int) * 1 < (0 : Int) * 181689786536897513800 := by decide +kernel
  have hBridge52 : q11EdgeS005G017082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-93534805584747653301 : Int) * (158521839333 : Int) * (99885016472729077641562711654400 : Int) = (-14827309422948758611929909088233 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge57 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi) = N3.frac (-14827309422948758611929909088233) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-93534805584747653301 : Int) * (39630459833 : Int) * (24971254118182269410390677913600 : Int) = (-3706827355713805951586290358733 : Int) * 181689786536897513800 * 137438953472 := by decide +kernel
  have hBridge62 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo) = N3.frac (-3706827355713805951586290358733) (24971254118182269410390677913600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-576030684793527296832721875 : Int) * 99885016472729077641562711654400 + (-14827309422948758611929909088233 : Int) * 7803516911931959190747086848) * (99885016472729077641562711654400 : Int) = (-22200502188305908011388749088233 : Int) * 7803516911931959190747086848 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) = N3.frac (-22200502188305908011388749088233) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-2304122739141694349021109375 : Int) * 24971254118182269410390677913600 + (-3706827355713805951586290358733 : Int) * 31214067647727836762988347392) * (24971254118182269410390677913600 : Int) = (-5550125547027161430803177858733 : Int) * 31214067647727836762988347392 * 24971254118182269410390677913600 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) = N3.frac (-5550125547027161430803177858733) (24971254118182269410390677913600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G017082P01.g.lo = N3.frac (5395103909) (1099511627776) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G017082P01.g.hi = N3.frac (674387989) (137438953472) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G017082P01.l.lo = N3.frac (41195796039) (1099511627776) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G017082P01.l.hi = N3.frac (5149474505) (137438953472) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G017082P01.a.lo = N3.frac (94920465359) (549755813888) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G017082P01.a.hi = N3.frac (5932529085) (34359738368) := by simp only [q11EdgeS005G017082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G017082PE.getD 1 dflt).g.lo = q11EdgeS005G017082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G017082PE.getD 1 dflt).g.lo = N3.frac (5395103909) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G017082PE.getD 1 dflt).g.hi = q11EdgeS005G017082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G017082PE.getD 1 dflt).g.hi = N3.frac (674387989) (137438953472) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G017082PE.getD 1 dflt).l.lo = q11EdgeS005G017082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G017082PE.getD 1 dflt).l.lo = N3.frac (41195796039) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G017082PE.getD 1 dflt).l.hi = q11EdgeS005G017082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G017082PE.getD 1 dflt).l.hi = N3.frac (5149474505) (137438953472) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G017082PE.getD 1 dflt).a.lo = q11EdgeS005G017082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G017082PE.getD 1 dflt).a.lo = N3.frac (94920465359) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G017082PE.getD 1 dflt).a.hi = q11EdgeS005G017082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G017082PE.getD 1 dflt).a.hi = N3.frac (5932529085) (34359738368) := hBridge89.trans hBridge78
  have hInt91 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-1037274825912900000 : Int) * (5149474505 : Int) * (3901758455965979595373543424 : Int) = (-166919383459899746894203125 : Int) * 908448932684487569 * 137438953472 := by decide +kernel
  have hBridge95 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) = N3.frac (-166919383459899746894203125) (3901758455965979595373543424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-1037274825912900000 : Int) * (41195796039 : Int) * (31214067647727836762988347392 : Int) = (-1335355067646783136843846875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge100 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) = N3.frac (-1335355067646783136843846875) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1248562705909113470519533895680 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-93534805584747653301 : Int) * (5932529085 : Int) * (1248562705909113470519533895680 : Int) = (-110979590918267177118735751917 : Int) * 181689786536897513800 * 34359738368 := by decide +kernel
  have hBridge105 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi) = N3.frac (-110979590918267177118735751917) (1248562705909113470519533895680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-93534805584747653301 : Int) * (94920465359 : Int) * (99885016472729077641562711654400 : Int) = (-8878367273367839363914112500059 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo) = N3.frac (-8878367273367839363914112500059) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (1248562705909113470519533895680 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1248562705909113470519533895680 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-166919383459899746894203125 : Int) * 1248562705909113470519533895680 + (-110979590918267177118735751917 : Int) * 3901758455965979595373543424) * (1248562705909113470519533895680 : Int) = (-164393793625435096124880751917 : Int) * 3901758455965979595373543424 * 1248562705909113470519533895680 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) = N3.frac (-164393793625435096124880751917) (1248562705909113470519533895680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-1335355067646783136843846875 : Int) * 99885016472729077641562711654400 + (-8878367273367839363914112500059 : Int) * 31214067647727836762988347392) * (99885016472729077641562711654400 : Int) = (-13151503489837545401814422500059 : Int) * 31214067647727836762988347392 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) = N3.frac (-13151503489837545401814422500059) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G017082P02.g.lo = N3.frac (1345959663) (1099511627776) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G017082P02.g.hi = N3.frac (672979833) (549755813888) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G017082P02.l.lo = N3.frac (26219355407) (1099511627776) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G017082P02.l.hi = N3.frac (1638709713) (68719476736) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G017082P02.a.lo = N3.frac (28657675697) (549755813888) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G017082P02.a.hi = N3.frac (14328837849) (274877906944) := by simp only [q11EdgeS005G017082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G017082PE.getD 2 dflt).g.lo = q11EdgeS005G017082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G017082PE.getD 2 dflt).g.lo = N3.frac (1345959663) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G017082PE.getD 2 dflt).g.hi = q11EdgeS005G017082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G017082PE.getD 2 dflt).g.hi = N3.frac (672979833) (549755813888) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G017082PE.getD 2 dflt).l.lo = q11EdgeS005G017082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G017082PE.getD 2 dflt).l.lo = N3.frac (26219355407) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G017082PE.getD 2 dflt).l.hi = q11EdgeS005G017082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G017082PE.getD 2 dflt).l.hi = N3.frac (1638709713) (68719476736) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G017082PE.getD 2 dflt).a.lo = q11EdgeS005G017082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G017082PE.getD 2 dflt).a.lo = N3.frac (28657675697) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G017082PE.getD 2 dflt).a.hi = q11EdgeS005G017082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G017082PE.getD 2 dflt).a.hi = N3.frac (14328837849) (274877906944) := hBridge137.trans hBridge126
  have hInt139 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (1950879227982989797686771712 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-1037274825912900000 : Int) * (1638709713 : Int) * (1950879227982989797686771712 : Int) = (-53118510383557916312428125 : Int) * 908448932684487569 * 68719476736 := by decide +kernel
  have hBridge143 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) = N3.frac (-53118510383557916312428125) (1950879227982989797686771712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-1037274825912900000 : Int) * (26219355407 : Int) * (31214067647727836762988347392 : Int) = (-849896166104511822689071875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) = N3.frac (-849896166104511822689071875) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-93534805584747653301 : Int) * (14328837849 : Int) * (49942508236364538820781355827200 : Int) = (-1340245062461588751733298589549 : Int) * 181689786536897513800 * 274877906944 := by decide +kernel
  have hBridge153 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi) = N3.frac (-1340245062461588751733298589549) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-93534805584747653301 : Int) * (28657675697 : Int) * (99885016472729077641562711654400 : Int) = (-2680490124829642697881849525797 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo) = N3.frac (-2680490124829642697881849525797) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (1950879227982989797686771712 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-53118510383557916312428125 : Int) * 49942508236364538820781355827200 + (-1340245062461588751733298589549 : Int) * 1950879227982989797686771712) * (49942508236364538820781355827200 : Int) = (-2700078928280671409331458589549 : Int) * 1950879227982989797686771712 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) = N3.frac (-2700078928280671409331458589549) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-849896166104511822689071875 : Int) * 99885016472729077641562711654400 + (-2680490124829642697881849525797 : Int) * 31214067647727836762988347392) * (99885016472729077641562711654400 : Int) = (-5400157856364080530486879525797 : Int) * 31214067647727836762988347392 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) = N3.frac (-5400157856364080530486879525797) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G017082P03.g.lo = N3.frac (-458888733) (274877906944) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G017082P03.g.hi = N3.frac (-1835554929) (1099511627776) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G017082P03.l.lo = N3.frac (27415499491) (1099511627776) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G017082P03.l.hi = N3.frac (6853874873) (274877906944) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G017082P03.a.lo = N3.frac (-9611241823) (137438953472) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G017082P03.a.hi = N3.frac (-38444967291) (549755813888) := by simp only [q11EdgeS005G017082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G017082PE.getD 3 dflt).g.lo = q11EdgeS005G017082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G017082PE.getD 3 dflt).g.lo = N3.frac (-458888733) (274877906944) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G017082PE.getD 3 dflt).g.hi = q11EdgeS005G017082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G017082PE.getD 3 dflt).g.hi = N3.frac (-1835554929) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G017082PE.getD 3 dflt).l.lo = q11EdgeS005G017082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G017082PE.getD 3 dflt).l.lo = N3.frac (27415499491) (1099511627776) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G017082PE.getD 3 dflt).l.hi = q11EdgeS005G017082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G017082PE.getD 3 dflt).l.hi = N3.frac (6853874873) (274877906944) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G017082PE.getD 3 dflt).a.lo = q11EdgeS005G017082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G017082PE.getD 3 dflt).a.lo = N3.frac (-9611241823) (137438953472) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G017082PE.getD 3 dflt).a.hi = q11EdgeS005G017082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G017082PE.getD 3 dflt).a.hi = N3.frac (-38444967291) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-1037274825912900000 : Int) * (6853874873 : Int) * (7803516911931959190747086848 : Int) = (-222167245803746081142553125 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge191 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) = N3.frac (-222167245803746081142553125) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-1037274825912900000 : Int) * (27415499491 : Int) * (31214067647727836762988347392 : Int) = (-888668983182569486260434375 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge196 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) = N3.frac (-888668983182569486260434375) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-93534805584747653301 : Int) * (-38444967291 : Int) * (99885016472729077641562711654400 : Int) = (3595942541275667659645953177591 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi) = N3.frac (3595942541275667659645953177591) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-93534805584747653301 : Int) * (-9611241823 : Int) * (24971254118182269410390677913600 : Int) = (898985635342300616307675207723 : Int) * 181689786536897513800 * 137438953472 := by decide +kernel
  have hBridge206 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo) = N3.frac (898985635342300616307675207723) (24971254118182269410390677913600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-222167245803746081142553125 : Int) * 99885016472729077641562711654400 + (3595942541275667659645953177591 : Int) * 7803516911931959190747086848) * (99885016472729077641562711654400 : Int) = (752201794987717821021273177591 : Int) * 7803516911931959190747086848 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) = N3.frac (752201794987717821021273177591) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-888668983182569486260434375 : Int) * 24971254118182269410390677913600 + (898985635342300616307675207723 : Int) * 31214067647727836762988347392) * (24971254118182269410390677913600 : Int) = (188050448796245027299327707723 : Int) * 31214067647727836762988347392 * 24971254118182269410390677913600 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) = N3.frac (188050448796245027299327707723) (24971254118182269410390677913600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G017082P04.g.lo = N3.frac (-6179372029) (1099511627776) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G017082P04.g.hi = N3.frac (-3089686013) (549755813888) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G017082P04.l.lo = N3.frac (44680525767) (1099511627776) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G017082P04.l.hi = N3.frac (5585065721) (137438953472) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G017082P04.a.lo = N3.frac (-208849796607) (1099511627776) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G017082P04.a.hi = N3.frac (-208849796605) (1099511627776) := by simp only [q11EdgeS005G017082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G017082PE.getD 4 dflt).g.lo = q11EdgeS005G017082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G017082PE.getD 4 dflt).g.lo = N3.frac (-6179372029) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G017082PE.getD 4 dflt).g.hi = q11EdgeS005G017082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G017082PE.getD 4 dflt).g.hi = N3.frac (-3089686013) (549755813888) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G017082PE.getD 4 dflt).l.lo = q11EdgeS005G017082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G017082PE.getD 4 dflt).l.lo = N3.frac (44680525767) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G017082PE.getD 4 dflt).l.hi = q11EdgeS005G017082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G017082PE.getD 4 dflt).l.hi = N3.frac (5585065721) (137438953472) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G017082PE.getD 4 dflt).a.lo = q11EdgeS005G017082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G017082PE.getD 4 dflt).a.lo = N3.frac (-208849796607) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G017082PE.getD 4 dflt).a.hi = q11EdgeS005G017082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G017082PE.getD 4 dflt).a.hi = N3.frac (-208849796605) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-1037274825912900000 : Int) * (5585065721 : Int) * (3901758455965979595373543424 : Int) = (-181039002295699385053153125 : Int) * 908448932684487569 * 137438953472 := by decide +kernel
  have hBridge239 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) = N3.frac (-181039002295699385053153125) (3901758455965979595373543424) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-1037274825912900000 : Int) * (44680525767 : Int) * (31214067647727836762988347392 : Int) = (-1448312018333180242115446875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) = N3.frac (-1448312018333180242115446875) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-93534805584747653301 : Int) * (-208849796605 : Int) * (39954006589091631056625084661760 : Int) = (3906945024372553096432981368621 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi) = N3.frac (3906945024372553096432981368621) (39954006589091631056625084661760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-93534805584747653301 : Int) * (-208849796607 : Int) * (199770032945458155283125423308800 : Int) = (19534725122049835093334402149707 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo) = N3.frac (19534725122049835093334402149707) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (3901758455965979595373543424 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-181039002295699385053153125 : Int) * 39954006589091631056625084661760 + (3906945024372553096432981368621 : Int) * 3901758455965979595373543424) * (39954006589091631056625084661760 : Int) = (2053105640864591393488693368621 : Int) * 3901758455965979595373543424 * 39954006589091631056625084661760 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) = N3.frac (2053105640864591393488693368621) (39954006589091631056625084661760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-1448312018333180242115446875 : Int) * 199770032945458155283125423308800 + (19534725122049835093334402149707 : Int) * 31214067647727836762988347392) * (199770032945458155283125423308800 : Int) = (10265528204717481543795542149707 : Int) * 31214067647727836762988347392 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) = N3.frac (10265528204717481543795542149707) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G017082P05.g.lo = N3.frac (-3404131511) (274877906944) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G017082P05.g.hi = N3.frac (-13616526041) (1099511627776) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G017082P05.l.lo = N3.frac (38286441235) (549755813888) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G017082P05.l.hi = N3.frac (76572882471) (1099511627776) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G017082P05.a.lo = N3.frac (-335013838811) (1099511627776) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G017082P05.a.hi = N3.frac (-335013838809) (1099511627776) := by simp only [q11EdgeS005G017082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G017082PE.getD 5 dflt).g.lo = q11EdgeS005G017082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G017082PE.getD 5 dflt).g.lo = N3.frac (-3404131511) (274877906944) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G017082PE.getD 5 dflt).g.hi = q11EdgeS005G017082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G017082PE.getD 5 dflt).g.hi = N3.frac (-13616526041) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G017082PE.getD 5 dflt).l.lo = q11EdgeS005G017082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G017082PE.getD 5 dflt).l.lo = N3.frac (38286441235) (549755813888) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G017082PE.getD 5 dflt).l.hi = q11EdgeS005G017082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G017082PE.getD 5 dflt).l.hi = N3.frac (76572882471) (1099511627776) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G017082PE.getD 5 dflt).a.lo = q11EdgeS005G017082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G017082PE.getD 5 dflt).a.lo = N3.frac (-335013838811) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G017082PE.getD 5 dflt).a.hi = q11EdgeS005G017082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G017082PE.getD 5 dflt).a.hi = N3.frac (-335013838809) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-1037274825912900000 : Int) * (76572882471 : Int) * (31214067647727836762988347392 : Int) = (-2482097604211108655711746875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge287 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) = N3.frac (-2482097604211108655711746875) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-1037274825912900000 : Int) * (38286441235 : Int) * (15607033823863918381494173696 : Int) = (-1241048802089346908700984375 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge292 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) = N3.frac (-1241048802089346908700984375) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-93534805584747653301 : Int) * (-335013838809 : Int) * (199770032945458155283125423308800 : Int) = (31335454281199803311922230758509 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi) = N3.frac (31335454281199803311922230758509) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-93534805584747653301 : Int) * (-335013838811 : Int) * (199770032945458155283125423308800 : Int) = (31335454281386872923091726065111 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo) = N3.frac (31335454281386872923091726065111) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-2482097604211108655711746875 : Int) * 199770032945458155283125423308800 + (31335454281199803311922230758509 : Int) * 31214067647727836762988347392) * (199770032945458155283125423308800 : Int) = (15450029614248707915367050758509 : Int) * 31214067647727836762988347392 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) = N3.frac (15450029614248707915367050758509) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-1241048802089346908700984375 : Int) * 199770032945458155283125423308800 + (31335454281386872923091726065111 : Int) * 15607033823863918381494173696) * (199770032945458155283125423308800 : Int) = (15450029614643232491719126065111 : Int) * 15607033823863918381494173696 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) = N3.frac (15450029614643232491719126065111) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G017082P06.g.lo = N3.frac (-25832372207) (1099511627776) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G017082P06.g.hi = N3.frac (-25832372203) (1099511627776) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G017082P06.l.lo = N3.frac (60342904457) (549755813888) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G017082P06.l.hi = N3.frac (241371617831) (2199023255552) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G017082P06.a.lo = N3.frac (-452717710875) (1099511627776) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G017082P06.a.hi = N3.frac (-452717710873) (1099511627776) := by simp only [q11EdgeS005G017082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G017082PE.getD 6 dflt).g.lo = q11EdgeS005G017082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G017082PE.getD 6 dflt).g.lo = N3.frac (-25832372207) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G017082PE.getD 6 dflt).g.hi = q11EdgeS005G017082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G017082PE.getD 6 dflt).g.hi = N3.frac (-25832372203) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G017082PE.getD 6 dflt).l.lo = q11EdgeS005G017082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G017082PE.getD 6 dflt).l.lo = N3.frac (60342904457) (549755813888) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G017082PE.getD 6 dflt).l.hi = q11EdgeS005G017082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G017082PE.getD 6 dflt).l.hi = N3.frac (241371617831) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G017082PE.getD 6 dflt).a.lo = q11EdgeS005G017082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G017082PE.getD 6 dflt).a.lo = N3.frac (-452717710875) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G017082PE.getD 6 dflt).a.hi = q11EdgeS005G017082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G017082PE.getD 6 dflt).a.hi = N3.frac (-452717710873) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-1037274825912900000 : Int) * (241371617831 : Int) * (62428135295455673525976694784 : Int) = (-7824021964561423577903746875 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) = N3.frac (-7824021964561423577903746875) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-1037274825912900000 : Int) * (60342904457 : Int) * (15607033823863918381494173696 : Int) = (-1956005491116044765743603125 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge340 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) = N3.frac (-1956005491116044765743603125) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-93534805584747653301 : Int) * (-452717710873 : Int) * (199770032945458155283125423308800 : Int) = (42344863071278053805787362041773 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi) = N3.frac (42344863071278053805787362041773) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-93534805584747653301 : Int) * (-452717710875 : Int) * (7990801317818326211325016932352 : Int) = (1693794522858604936678274293935 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo) = N3.frac (1693794522858604936678274293935) (7990801317818326211325016932352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-7824021964561423577903746875 : Int) * 199770032945458155283125423308800 + (42344863071278053805787362041773 : Int) * 62428135295455673525976694784) * (199770032945458155283125423308800 : Int) = (17307992784681498356495372041773 : Int) * 62428135295455673525976694784 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) = N3.frac (17307992784681498356495372041773) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-1956005491116044765743603125 : Int) * 7990801317818326211325016932352 + (1693794522858604936678274293935 : Int) * 15607033823863918381494173696) * (7990801317818326211325016932352 : Int) = (692319711407190016617549493935 : Int) * 15607033823863918381494173696 * 7990801317818326211325016932352 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) = N3.frac (692319711407190016617549493935) (7990801317818326211325016932352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G017082P07.g.lo = N3.frac (-44178762855) (1099511627776) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G017082P07.g.hi = N3.frac (-44178762437) (1099511627776) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G017082P07.l.lo = N3.frac (348359748585) (2199023255552) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G017082P07.l.hi = N3.frac (348359750037) (2199023255552) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G017082P07.a.lo = N3.frac (-280194713943) (549755813888) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G017082P07.a.hi = N3.frac (-140097356971) (274877906944) := by simp only [q11EdgeS005G017082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G017082PE.getD 7 dflt).g.lo = q11EdgeS005G017082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G017082PE.getD 7 dflt).g.lo = N3.frac (-44178762855) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G017082PE.getD 7 dflt).g.hi = q11EdgeS005G017082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G017082PE.getD 7 dflt).g.hi = N3.frac (-44178762437) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G017082PE.getD 7 dflt).l.lo = q11EdgeS005G017082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G017082PE.getD 7 dflt).l.lo = N3.frac (348359748585) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G017082PE.getD 7 dflt).l.hi = q11EdgeS005G017082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G017082PE.getD 7 dflt).l.hi = N3.frac (348359750037) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G017082PE.getD 7 dflt).a.lo = q11EdgeS005G017082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G017082PE.getD 7 dflt).a.lo = N3.frac (-280194713943) (549755813888) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G017082PE.getD 7 dflt).a.hi = q11EdgeS005G017082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G017082PE.getD 7 dflt).a.hi = N3.frac (-140097356971) (274877906944) := hBridge377.trans hBridge366
  have hInt379 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-1037274825912900000 : Int) * (348359750037 : Int) * (62428135295455673525976694784 : Int) = (-11292024971084079197930540625 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) = N3.frac (-11292024971084079197930540625) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-1037274825912900000 : Int) * (348359748585 : Int) * (62428135295455673525976694784 : Int) = (-11292024924017733972132703125 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) = N3.frac (-11292024924017733972132703125) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-93534805584747653301 : Int) * (-140097356971 : Int) * (49942508236364538820781355827200 : Int) = (13103979047219476377464743511271 : Int) * 181689786536897513800 * 274877906944 := by decide +kernel
  have hBridge393 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi) = N3.frac (13103979047219476377464743511271) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-93534805584747653301 : Int) * (-280194713943 : Int) * (99885016472729077641562711654400 : Int) = (26207958094532487560514234675843 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge398 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo) = N3.frac (26207958094532487560514234675843) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-11292024971084079197930540625 : Int) * 49942508236364538820781355827200 + (13103979047219476377464743511271 : Int) * 62428135295455673525976694784) * (49942508236364538820781355827200 : Int) = (4070359070352213019120311011271 : Int) * 62428135295455673525976694784 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) = N3.frac (4070359070352213019120311011271) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-11292024924017733972132703125 : Int) * 99885016472729077641562711654400 + (26207958094532487560514234675843 : Int) * 62428135295455673525976694784) * (99885016472729077641562711654400 : Int) = (8140718216104113205101909675843 : Int) * 62428135295455673525976694784 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) = N3.frac (8140718216104113205101909675843) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G017082P08.g.lo = N3.frac (-17412833563) (274877906944) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G017082P08.g.hi = N3.frac (-34825667121) (549755813888) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G017082P08.l.lo = N3.frac (468524648385) (2199023255552) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G017082P08.l.hi = N3.frac (468524648405) (2199023255552) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G017082P08.a.lo = N3.frac (-164366266061) (274877906944) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G017082P08.a.hi = N3.frac (-328732532121) (549755813888) := by simp only [q11EdgeS005G017082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G017082PE.getD 8 dflt).g.lo = q11EdgeS005G017082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G017082PE.getD 8 dflt).g.lo = N3.frac (-17412833563) (274877906944) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G017082PE.getD 8 dflt).g.hi = q11EdgeS005G017082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G017082PE.getD 8 dflt).g.hi = N3.frac (-34825667121) (549755813888) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G017082PE.getD 8 dflt).l.lo = q11EdgeS005G017082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G017082PE.getD 8 dflt).l.lo = N3.frac (468524648385) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G017082PE.getD 8 dflt).l.hi = q11EdgeS005G017082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G017082PE.getD 8 dflt).l.hi = N3.frac (468524648405) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G017082PE.getD 8 dflt).a.lo = q11EdgeS005G017082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G017082PE.getD 8 dflt).a.lo = N3.frac (-164366266061) (274877906944) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G017082PE.getD 8 dflt).a.hi = q11EdgeS005G017082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G017082PE.getD 8 dflt).a.hi = N3.frac (-328732532121) (549755813888) := hBridge425.trans hBridge414
  have hInt427 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-1037274825912900000 : Int) * (468524648405 : Int) * (62428135295455673525976694784 : Int) = (-15187150722193720489185140625 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) = N3.frac (-15187150722193720489185140625) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-1037274825912900000 : Int) * (468524648385 : Int) * (62428135295455673525976694784 : Int) = (-15187150721545423722989578125 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) = N3.frac (-15187150721545423722989578125) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-93534805584747653301 : Int) * (-328732532121 : Int) * (99885016472729077641562711654400 : Int) = (30747933481319548126450354181421 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge441 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi) = N3.frac (30747933481319548126450354181421) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-93534805584747653301 : Int) * (-164366266061 : Int) * (49942508236364538820781355827200 : Int) = (15373966740706541466017550917361 : Int) * 181689786536897513800 * 274877906944 := by decide +kernel
  have hBridge446 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo) = N3.frac (15373966740706541466017550917361) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-15187150722193720489185140625 : Int) * 99885016472729077641562711654400 + (30747933481319548126450354181421 : Int) * 62428135295455673525976694784) * (99885016472729077641562711654400 : Int) = (6448492325809595343754129181421 : Int) * 62428135295455673525976694784 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi)) = N3.frac (6448492325809595343754129181421) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-15187150721545423722989578125 : Int) * 49942508236364538820781355827200 + (15373966740706541466017550917361 : Int) * 62428135295455673525976694784) * (49942508236364538820781355827200 : Int) = (3224246163470202487625888417361 : Int) * 62428135295455673525976694784 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo)) = N3.frac (3224246163470202487625888417361) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G017082F00.g.lo = N3.frac (186368676387) (1099511627776) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G017082F00.g.hi = N3.frac (23296084549) (137438953472) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G017082F00.l.lo = N3.frac (844486632071) (2199023255552) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G017082F00.l.hi = N3.frac (844486632073) (2199023255552) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G017082F00.a.lo = N3.frac (879769701069) (1099511627776) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G017082F00.a.hi = N3.frac (879769701071) (1099511627776) := by simp only [q11EdgeS005G017082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G017082FE.getD 0 dflt).g.lo = q11EdgeS005G017082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G017082FE.getD 0 dflt).g.lo = N3.frac (186368676387) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G017082FE.getD 0 dflt).g.hi = q11EdgeS005G017082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G017082FE.getD 0 dflt).g.hi = N3.frac (23296084549) (137438953472) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G017082FE.getD 0 dflt).l.lo = q11EdgeS005G017082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G017082FE.getD 0 dflt).l.lo = N3.frac (844486632071) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G017082FE.getD 0 dflt).l.hi = q11EdgeS005G017082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G017082FE.getD 0 dflt).l.hi = N3.frac (844486632073) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G017082FE.getD 0 dflt).a.lo = q11EdgeS005G017082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G017082FE.getD 0 dflt).a.lo = N3.frac (879769701069) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G017082FE.getD 0 dflt).a.hi = q11EdgeS005G017082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G017082FE.getD 0 dflt).a.hi = N3.frac (879769701071) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-1037274825912900000 : Int) * (844486632073 : Int) * (62428135295455673525976694784 : Int) = (-27373897633415384645138803125 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) = N3.frac (-27373897633415384645138803125) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-1037274825912900000 : Int) * (844486632071 : Int) * (62428135295455673525976694784 : Int) = (-27373897633350554968519246875 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) = N3.frac (-27373897633350554968519246875) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-93534805584747653301 : Int) * (879769701071 : Int) * (199770032945458155283125423308800 : Int) = (-82289087949027544301589516385371 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi) = N3.frac (-82289087949027544301589516385371) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-93534805584747653301 : Int) * (879769701069 : Int) * (199770032945458155283125423308800 : Int) = (-82289087948840474690420021078769 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo) = N3.frac (-82289087948840474690420021078769) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-27373897633415384645138803125 : Int) * 199770032945458155283125423308800 + (-82289087949027544301589516385371 : Int) * 62428135295455673525976694784) * (199770032945458155283125423308800 : Int) = (-169885560375956775166033686385371 : Int) * 62428135295455673525976694784 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) = N3.frac (-169885560375956775166033686385371) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-27373897633350554968519246875 : Int) * 199770032945458155283125423308800 + (-82289087948840474690420021078769 : Int) * 62428135295455673525976694784) * (199770032945458155283125423308800 : Int) = (-169885560375562250589681611078769 : Int) * 62428135295455673525976694784 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) = N3.frac (-169885560375562250589681611078769) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G017082F01.g.lo = N3.frac (431783215405) (549755813888) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G017082F01.g.hi = N3.frac (863566430841) (1099511627776) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G017082F01.l.lo = N3.frac (1825813133667) (2199023255552) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G017082F01.l.hi = N3.frac (912906566847) (1099511627776) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G017082F01.a.lo = N3.frac (1219011593495) (1099511627776) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G017082F01.a.hi = N3.frac (1219011593497) (1099511627776) := by simp only [q11EdgeS005G017082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G017082FE.getD 1 dflt).g.lo = q11EdgeS005G017082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G017082FE.getD 1 dflt).g.lo = N3.frac (431783215405) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G017082FE.getD 1 dflt).g.hi = q11EdgeS005G017082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G017082FE.getD 1 dflt).g.hi = N3.frac (863566430841) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G017082FE.getD 1 dflt).l.lo = q11EdgeS005G017082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G017082FE.getD 1 dflt).l.lo = N3.frac (1825813133667) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G017082FE.getD 1 dflt).l.hi = q11EdgeS005G017082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G017082FE.getD 1 dflt).l.hi = N3.frac (912906566847) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G017082FE.getD 1 dflt).a.lo = q11EdgeS005G017082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G017082FE.getD 1 dflt).a.lo = N3.frac (1219011593495) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G017082FE.getD 1 dflt).a.hi = q11EdgeS005G017082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G017082FE.getD 1 dflt).a.hi = N3.frac (1219011593497) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-1037274825912900000 : Int) * (912906566847 : Int) * (31214067647727836762988347392 : Int) = (-29591718756280160364050821875 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) = N3.frac (-29591718756280160364050821875) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-1037274825912900000 : Int) * (1825813133667 : Int) * (62428135295455673525976694784 : Int) = (-59183437511685120093737634375 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) = N3.frac (-59183437511685120093737634375) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-93534805584747653301 : Int) * (1219011593497 : Int) * (199770032945458155283125423308800 : Int) = (-114020012403295331729083302183597 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi) = N3.frac (-114020012403295331729083302183597) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-93534805584747653301 : Int) * (1219011593495 : Int) * (39954006589091631056625084661760 : Int) = (-22804002480621652423582761375399 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo) = N3.frac (-22804002480621652423582761375399) (39954006589091631056625084661760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-29591718756280160364050821875 : Int) * 199770032945458155283125423308800 + (-114020012403295331729083302183597 : Int) * 31214067647727836762988347392) * (199770032945458155283125423308800 : Int) = (-303407012443488358059008562183597 : Int) * 31214067647727836762988347392 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) = N3.frac (-303407012443488358059008562183597) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-59183437511685120093737634375 : Int) * 39954006589091631056625084661760 + (-22804002480621652423582761375399 : Int) * 62428135295455673525976694784) * (39954006589091631056625084661760 : Int) = (-60681402488100129283574847375399 : Int) * 62428135295455673525976694784 * 39954006589091631056625084661760 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) = N3.frac (-60681402488100129283574847375399) (39954006589091631056625084661760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G017082F02.g.lo = N3.frac (1971679713011) (1099511627776) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G017082F02.g.hi = N3.frac (492919928259) (274877906944) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G017082F02.l.lo = N3.frac (1285781240397) (1099511627776) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G017082F02.l.hi = N3.frac (321445310101) (274877906944) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G017082F02.a.lo = N3.frac (85733463741) (68719476736) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G017082F02.a.hi = N3.frac (685867709929) (549755813888) := by simp only [q11EdgeS005G017082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G017082FE.getD 2 dflt).g.lo = q11EdgeS005G017082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G017082FE.getD 2 dflt).g.lo = N3.frac (1971679713011) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G017082FE.getD 2 dflt).g.hi = q11EdgeS005G017082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G017082FE.getD 2 dflt).g.hi = N3.frac (492919928259) (274877906944) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G017082FE.getD 2 dflt).l.lo = q11EdgeS005G017082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G017082FE.getD 2 dflt).l.lo = N3.frac (1285781240397) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G017082FE.getD 2 dflt).l.hi = q11EdgeS005G017082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G017082FE.getD 2 dflt).l.hi = N3.frac (321445310101) (274877906944) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G017082FE.getD 2 dflt).a.lo = q11EdgeS005G017082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G017082FE.getD 2 dflt).a.lo = N3.frac (85733463741) (68719476736) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G017082FE.getD 2 dflt).a.hi = q11EdgeS005G017082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G017082FE.getD 2 dflt).a.hi = N3.frac (685867709929) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-1037274825912900000 : Int) * (321445310101 : Int) * (7803516911931959190747086848 : Int) = (-10419597752360404091131340625 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge575 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) = N3.frac (-10419597752360404091131340625) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-1037274825912900000 : Int) * (1285781240397 : Int) * (31214067647727836762988347392 : Int) = (-41678391009214712496356915625 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) = N3.frac (-41678391009214712496356915625) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-93534805584747653301 : Int) * (685867709929 : Int) * (99885016472729077641562711654400 : Int) = (-64152502905065112700913727325629 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi) = N3.frac (-64152502905065112700913727325629) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (12485627059091134705195338956800 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-93534805584747653301 : Int) * (85733463741 : Int) * (12485627059091134705195338956800 : Int) = (-8019062863121447236916122459041 : Int) * 181689786536897513800 * 68719476736 := by decide +kernel
  have hBridge590 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo) = N3.frac (-8019062863121447236916122459041) (12485627059091134705195338956800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-10419597752360404091131340625 : Int) * 99885016472729077641562711654400 + (-64152502905065112700913727325629 : Int) * 7803516911931959190747086848) * (99885016472729077641562711654400 : Int) = (-197523354135278285067394887325629 : Int) * 7803516911931959190747086848 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) = N3.frac (-197523354135278285067394887325629) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (12485627059091134705195338956800 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (12485627059091134705195338956800 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-41678391009214712496356915625 : Int) * 12485627059091134705195338956800 + (-8019062863121447236916122459041 : Int) * 31214067647727836762988347392) * (12485627059091134705195338956800 : Int) = (-24690419266807332235458888709041 : Int) * 31214067647727836762988347392 * 12485627059091134705195338956800 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) = N3.frac (-24690419266807332235458888709041) (12485627059091134705195338956800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G017082F03.g.lo = N3.frac (3406652835839) (1099511627776) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G017082F03.g.hi = N3.frac (3406652835847) (1099511627776) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G017082F03.l.lo = N3.frac (3145498045035) (2199023255552) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G017082F03.l.hi = N3.frac (3145498045037) (2199023255552) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G017082F03.a.lo = N3.frac (363838263977) (274877906944) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G017082F03.a.hi = N3.frac (727676527955) (549755813888) := by simp only [q11EdgeS005G017082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G017082FE.getD 3 dflt).g.lo = q11EdgeS005G017082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G017082FE.getD 3 dflt).g.lo = N3.frac (3406652835839) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G017082FE.getD 3 dflt).g.hi = q11EdgeS005G017082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G017082FE.getD 3 dflt).g.hi = N3.frac (3406652835847) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G017082FE.getD 3 dflt).l.lo = q11EdgeS005G017082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G017082FE.getD 3 dflt).l.lo = N3.frac (3145498045035) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G017082FE.getD 3 dflt).l.hi = q11EdgeS005G017082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G017082FE.getD 3 dflt).l.hi = N3.frac (3145498045037) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G017082FE.getD 3 dflt).a.lo = q11EdgeS005G017082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G017082FE.getD 3 dflt).a.lo = N3.frac (363838263977) (274877906944) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G017082FE.getD 3 dflt).a.hi = q11EdgeS005G017082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G017082FE.getD 3 dflt).a.hi = N3.frac (727676527955) (549755813888) := hBridge617.trans hBridge606
  have hInt619 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-1037274825912900000 : Int) * (3145498045037 : Int) * (62428135295455673525976694784 : Int) = (-101960810533597545588727415625 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) = N3.frac (-101960810533597545588727415625) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-1037274825912900000 : Int) * (3145498045035 : Int) * (62428135295455673525976694784 : Int) = (-101960810533532715912107859375 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) = N3.frac (-101960810533532715912107859375) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-93534805584747653301 : Int) * (727676527955 : Int) * (19977003294545815528312542330880 : Int) = (-13612616514171023171781154905891 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge633 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi) = N3.frac (-13612616514171023171781154905891) (19977003294545815528312542330880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-93534805584747653301 : Int) * (363838263977 : Int) * (49942508236364538820781355827200 : Int) = (-34031541285380790526660513438077 : Int) * 181689786536897513800 * 274877906944 := by decide +kernel
  have hBridge638 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo) = N3.frac (-34031541285380790526660513438077) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-101960810533597545588727415625 : Int) * 19977003294545815528312542330880 + (-13612616514171023171781154905891 : Int) * 62428135295455673525976694784) * (19977003294545815528312542330880 : Int) = (-46240075884922237760173927905891 : Int) * 62428135295455673525976694784 * 19977003294545815528312542330880 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)) = N3.frac (-46240075884922237760173927905891) (19977003294545815528312542330880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-101960810533532715912107859375 : Int) * 49942508236364538820781355827200 + (-34031541285380790526660513438077 : Int) * 62428135295455673525976694784) * (49942508236364538820781355827200 : Int) = (-115600189712206963256346800938077 : Int) * 62428135295455673525976694784 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)) = N3.frac (-115600189712206963256346800938077) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G017082F04.g.lo = N3.frac (637314686543) (137438953472) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G017082F04.g.hi = N3.frac (39832167909) (8589934592) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G017082F04.l.lo = N3.frac (1803337526501) (1099511627776) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G017082F04.l.hi = N3.frac (901668763251) (549755813888) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G017082F04.a.lo = N3.frac (1507546204133) (1099511627776) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G017082F04.a.hi = N3.frac (1507546204135) (1099511627776) := by simp only [q11EdgeS005G017082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G017082FE.getD 4 dflt).g.lo = q11EdgeS005G017082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G017082FE.getD 4 dflt).g.lo = N3.frac (637314686543) (137438953472) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G017082FE.getD 4 dflt).g.hi = q11EdgeS005G017082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G017082FE.getD 4 dflt).g.hi = N3.frac (39832167909) (8589934592) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G017082FE.getD 4 dflt).l.lo = q11EdgeS005G017082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G017082FE.getD 4 dflt).l.lo = N3.frac (1803337526501) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G017082FE.getD 4 dflt).l.hi = q11EdgeS005G017082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G017082FE.getD 4 dflt).l.hi = N3.frac (901668763251) (549755813888) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G017082FE.getD 4 dflt).a.lo = q11EdgeS005G017082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G017082FE.getD 4 dflt).a.lo = N3.frac (1507546204133) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G017082FE.getD 4 dflt).a.hi = q11EdgeS005G017082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G017082FE.getD 4 dflt).a.hi = N3.frac (1507546204135) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-1037274825912900000 : Int) * (901668763251 : Int) * (15607033823863918381494173696 : Int) = (-29227447169758777188963684375 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge671 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.hi) = N3.frac (-29227447169758777188963684375) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-1037274825912900000 : Int) * (1803337526501 : Int) * (31214067647727836762988347392 : Int) = (-58454894339485139539617590625 : Int) * 908448932684487569 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.lo) = N3.frac (-58454894339485139539617590625) (31214067647727836762988347392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-93534805584747653301 : Int) * (1507546204135 : Int) * (39954006589091631056625084661760 : Int) = (-28201608222758304757154310519927 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.hi) = N3.frac (-28201608222758304757154310519927) (39954006589091631056625084661760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-93534805584747653301 : Int) * (1507546204133 : Int) * (199770032945458155283125423308800 : Int) = (-141008041113604454174602057293033 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.lo) = N3.frac (-141008041113604454174602057293033) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-29227447169758777188963684375 : Int) * 39954006589091631056625084661760 + (-28201608222758304757154310519927 : Int) * 15607033823863918381494173696) * (39954006589091631056625084661760 : Int) = (-103023872977340774360901342519927 : Int) * 15607033823863918381494173696 * 39954006589091631056625084661760 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.hi)) = N3.frac (-103023872977340774360901342519927) (39954006589091631056625084661760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (31214067647727836762988347392 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-58454894339485139539617590625 : Int) * 199770032945458155283125423308800 + (-141008041113604454174602057293033 : Int) * 31214067647727836762988347392) * (199770032945458155283125423308800 : Int) = (-515119364886309347228154637293033 : Int) * 31214067647727836762988347392 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.lo)) = N3.frac (-515119364886309347228154637293033) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G017082E0.g.lo = N3.frac (20535713633) (549755813888) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G017082E0.g.hi = N3.frac (41071427933) (1099511627776) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G017082E0.l.lo = N3.frac (82941772475) (549755813888) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G017082E0.l.hi = N3.frac (331767092297) (2199023255552) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G017082E0.a.lo = N3.frac (545304362101) (1099511627776) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G017082E0.a.hi = N3.frac (545304362103) (1099511627776) := by simp only [q11EdgeS005G017082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-1037274825912900000 : Int) * (331767092297 : Int) * (62428135295455673525976694784 : Int) = (-10754176653312490674466603125 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) = N3.frac (-10754176653312490674466603125) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-1037274825912900000 : Int) * (82941772475 : Int) * (15607033823863918381494173696 : Int) = (-2688544143903530811482109375 : Int) * 908448932684487569 * 549755813888 := by decide +kernel
  have hBridge712 : (q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) = N3.frac (-2688544143903530811482109375) (15607033823863918381494173696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-93534805584747653301 : Int) * (545304362103 : Int) * (199770032945458155283125423308800 : Int) = (-51004937493818940989528007252003 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi) = N3.frac (-51004937493818940989528007252003) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-93534805584747653301 : Int) * (545304362101 : Int) * (199770032945458155283125423308800 : Int) = (-51004937493631871378358511945401 : Int) * 181689786536897513800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo) = N3.frac (-51004937493631871378358511945401) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-10754176653312490674466603125 : Int) * 199770032945458155283125423308800 + (-51004937493818940989528007252003 : Int) * 62428135295455673525976694784) * (199770032945458155283125423308800 : Int) = (-85418302784418911147821137252003 : Int) * 62428135295455673525976694784 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)) = N3.frac (-85418302784418911147821137252003) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (15607033823863918381494173696 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-2688544143903530811482109375 : Int) * 199770032945458155283125423308800 + (-51004937493631871378358511945401 : Int) * 15607033823863918381494173696) * (199770032945458155283125423308800 : Int) = (-85418302535597065765329511945401 : Int) * 15607033823863918381494173696 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)) = N3.frac (-85418302535597065765329511945401) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G017082E2.g.lo = N3.frac (-196727272343) (549755813888) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G017082E2.g.hi = N3.frac (-196727272339) (549755813888) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G017082E2.l.lo = N3.frac (1257652971393) (2199023255552) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G017082E2.l.hi = N3.frac (157206621425) (274877906944) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G017082E2.a.lo = N3.frac (-262618973793) (274877906944) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G017082E2.a.hi = N3.frac (-525237947585) (549755813888) := by simp only [q11EdgeS005G017082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-1037274825912900000 : Int) * (157206621425 : Int) * (7803516911931959190747086848 : Int) = (-5095827214717876572621328125 : Int) * 908448932684487569 * 274877906944 := by decide +kernel
  have hBridge743 : (q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) = N3.frac (-5095827214717876572621328125) (7803516911931959190747086848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-1037274825912900000 : Int) * (1257652971393 : Int) * (62428135295455673525976694784 : Int) = (-40766617717516108712802178125 : Int) * 908448932684487569 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) = N3.frac (-40766617717516108712802178125) (62428135295455673525976694784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-93534805584747653301 : Int) * (-525237947585 : Int) * (19977003294545815528312542330880 : Int) = (9825605862618970639992478045617 : Int) * 181689786536897513800 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi) = N3.frac (9825605862618970639992478045617) (19977003294545815528312542330880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (181689786536897513800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-93534805584747653301 : Int) * (-262618973793 : Int) * (49942508236364538820781355827200 : Int) = (24564014656594194002773568940693 : Int) * 181689786536897513800 * 274877906944 := by decide +kernel
  have hBridge758 : (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo) = N3.frac (24564014656594194002773568940693) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (7803516911931959190747086848 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-5095827214717876572621328125 : Int) * 19977003294545815528312542330880 + (9825605862618970639992478045617 : Int) * 7803516911931959190747086848) * (19977003294545815528312542330880 : Int) = (-3219711807058793385918121954383 : Int) * 7803516911931959190747086848 * 19977003294545815528312542330880 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi)) = N3.frac (-3219711807058793385918121954383) (19977003294545815528312542330880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (62428135295455673525976694784 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-40766617717516108712802178125 : Int) * 49942508236364538820781355827200 + (24564014656594194002773568940693 : Int) * 62428135295455673525976694784) * (49942508236364538820781355827200 : Int) = (-8049279517418692967468173559307 : Int) * 62428135295455673525976694784 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo)) = N3.frac (-8049279517418692967468173559307) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-22200502188305908011388749088233 : Int) * 99885016472729077641562711654400 - (-13151503489837545401814422500059 : Int) * 99885016472729077641562711654400) * (49942508236364538820781355827200 : Int) = (-4524499349234181304787163294087 : Int) * 99885016472729077641562711654400 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))) = N3.frac (-4524499349234181304787163294087) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (1248562705909113470519533895680 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-5550125547027161430803177858733 : Int) * 1248562705909113470519533895680 - (-164393793625435096124880751917 : Int) * 24971254118182269410390677913600) * (24971254118182269410390677913600 : Int) = (-2262249674518459508305562820393 : Int) * 24971254118182269410390677913600 * 1248562705909113470519533895680 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))) = N3.frac (-2262249674518459508305562820393) (24971254118182269410390677913600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-4524499349234181304787163294087 : Int) * (1560703382386391838149417369600000000000000 : Int) = (-10557165148213089711170047686203 : Int) * 93750000000 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)))) = N3.frac (-10557165148213089711170047686203) (1560703382386391838149417369600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (780351691193195919074708684800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-2262249674518459508305562820393 : Int) * (780351691193195919074708684800000000000000 : Int) = (-5278582573876405519379646580917 : Int) * 93750000000 * 24971254118182269410390677913600 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)))) = N3.frac (-5278582573876405519379646580917) (780351691193195919074708684800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 1560703382386391838149417369600000000000000 + (-10557165148213089711170047686203 : Int) * 1) * (1560703382386391838149417369600000000000000 : Int) = (-10557165148213089711170047686203 : Int) * 1 * 1560703382386391838149417369600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) = N3.frac (-10557165148213089711170047686203) (1560703382386391838149417369600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (780351691193195919074708684800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (780351691193195919074708684800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 780351691193195919074708684800000000000000 + (-5278582573876405519379646580917 : Int) * 1) * (780351691193195919074708684800000000000000 : Int) = (-5278582573876405519379646580917 : Int) * 1 * 780351691193195919074708684800000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) = N3.frac (-5278582573876405519379646580917) (780351691193195919074708684800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (1248562705909113470519533895680 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-164393793625435096124880751917 : Int) * 99885016472729077641562711654400 - (-5400157856364080530486879525797 : Int) * 1248562705909113470519533895680) * (99885016472729077641562711654400 : Int) = (-7751345633670727159503580627563 : Int) * 1248562705909113470519533895680 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))) = N3.frac (-7751345633670727159503580627563) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-13151503489837545401814422500059 : Int) * 49942508236364538820781355827200 - (-2700078928280671409331458589549 : Int) * 99885016472729077641562711654400) * (99885016472729077641562711654400 : Int) = (-7751345633276202583151505320961 : Int) * 99885016472729077641562711654400 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))) = N3.frac (-7751345633276202583151505320961) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-7751345633670727159503580627563 : Int) * (1 : Int) = (0 : Int) * 1 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-7751345633276202583151505320961 : Int) * (1 : Int) = (0 : Int) * 1 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-10557165148213089711170047686203 : Int) * 1 + (0 : Int) * 1560703382386391838149417369600000000000000) * (1560703382386391838149417369600000000000000 : Int) = (-10557165148213089711170047686203 : Int) * 1560703382386391838149417369600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) = N3.frac (-10557165148213089711170047686203) (1560703382386391838149417369600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (780351691193195919074708684800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (780351691193195919074708684800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-5278582573876405519379646580917 : Int) * 1 + (0 : Int) * 780351691193195919074708684800000000000000) * (780351691193195919074708684800000000000000 : Int) = (-5278582573876405519379646580917 : Int) * 780351691193195919074708684800000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) = N3.frac (-5278582573876405519379646580917) (780351691193195919074708684800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (9988501647272907764156271165440 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-2700078928280671409331458589549 : Int) * 24971254118182269410390677913600 - (188050448796245027299327707723 : Int) * 49942508236364538820781355827200) * (9988501647272907764156271165440 : Int) = (-615235965174632292786022800999 : Int) * 49942508236364538820781355827200 * 24971254118182269410390677913600 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))) = N3.frac (-615235965174632292786022800999) (9988501647272907764156271165440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-5400157856364080530486879525797 : Int) * 99885016472729077641562711654400 - (752201794987717821021273177591 : Int) * 99885016472729077641562711654400) * (24971254118182269410390677913600 : Int) = (-1538089912837949587877038175847 : Int) * 99885016472729077641562711654400 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))) = N3.frac (-1538089912837949587877038175847) (24971254118182269410390677913600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (9988501647272907764156271165440 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (49942508236364538820781355827200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-615235965174632292786022800999 : Int) * (49942508236364538820781355827200000000000 : Int) = (-883500636213107872509063873328122182249 : Int) * 15000000000 * 9988501647272907764156271165440 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)))) = N3.frac (-883500636213107872509063873328122182249) (49942508236364538820781355827200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (124856270590911347051953389568000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-1538089912837949587877038175847 : Int) * (124856270590911347051953389568000000000000 : Int) = (-2208751590391131865077280386828724757097 : Int) * 15000000000 * 24971254118182269410390677913600 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)))) = N3.frac (-2208751590391131865077280386828724757097) (124856270590911347051953389568000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (49942508236364538820781355827200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (6242813529545567352597669478400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-10557165148213089711170047686203 : Int) * 49942508236364538820781355827200000000000 + (-883500636213107872509063873328122182249 : Int) * 1560703382386391838149417369600000000000000) * (6242813529545567352597669478400000000000000 : Int) = (-110437579568867144656485343010695463525937 : Int) * 1560703382386391838149417369600000000000000 * 49942508236364538820781355827200000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) = N3.frac (-110437579568867144656485343010695463525937) (6242813529545567352597669478400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (780351691193195919074708684800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (124856270590911347051953389568000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-5278582573876405519379646580917 : Int) * 124856270590911347051953389568000000000000 + (-2208751590391131865077280386828724757097 : Int) * 780351691193195919074708684800000000000000) * (3121406764772783676298834739200000000000000 : Int) = (-55218789780892626922437631748236705251093 : Int) * 780351691193195919074708684800000000000000 * 124856270590911347051953389568000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) = N3.frac (-55218789780892626922437631748236705251093) (3121406764772783676298834739200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((752201794987717821021273177591 : Int) * 199770032945458155283125423308800 - (10265528204717481543795542149707 : Int) * 99885016472729077641562711654400) * (7990801317818326211325016932352 : Int) = (-350444984589681836070119831781 : Int) * 99885016472729077641562711654400 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))) = N3.frac (-350444984589681836070119831781) (7990801317818326211325016932352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((188050448796245027299327707723 : Int) * 39954006589091631056625084661760 - (2053105640864591393488693368621 : Int) * 24971254118182269410390677913600) * (199770032945458155283125423308800 : Int) = (-8761124613952996749048845181321 : Int) * 24971254118182269410390677913600 * 39954006589091631056625084661760 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))) = N3.frac (-8761124613952996749048845181321) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (998850164727290776415627116544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-350444984589681836070119831781 : Int) * (998850164727290776415627116544000000000000 : Int) = (-24173593937005833779940750848693069555383 : Int) * 375000000000 * 7990801317818326211325016932352 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)))) = N3.frac (-24173593937005833779940750848693069555383) (998850164727290776415627116544000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-8761124613952996749048845181321 : Int) * (24971254118182269410390677913600000000000000 : Int) = (-604339848370717461578039541923159938977603 : Int) * 375000000000 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)))) = N3.frac (-604339848370717461578039541923159938977603) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (6242813529545567352597669478400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (998850164727290776415627116544000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-110437579568867144656485343010695463525937 : Int) * 998850164727290776415627116544000000000000 + (-24173593937005833779940750848693069555383 : Int) * 6242813529545567352597669478400000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1046090166700614423124460143260108592988323 : Int) * 6242813529545567352597669478400000000000000 * 998850164727290776415627116544000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) = N3.frac (-1046090166700614423124460143260108592988323) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-55218789780892626922437631748236705251093 : Int) * 24971254118182269410390677913600000000000000 + (-604339848370717461578039541923159938977603 : Int) * 3121406764772783676298834739200000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1046090166617858476957540595909053580986347 : Int) * 3121406764772783676298834739200000000000000 * 24971254118182269410390677913600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) = N3.frac (-1046090166617858476957540595909053580986347) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((2053105640864591393488693368621 : Int) * 199770032945458155283125423308800 - (15450029614643232491719126065111 : Int) * 39954006589091631056625084661760) * (99885016472729077641562711654400 : Int) = (-2592250705160137762137829611003 : Int) * 39954006589091631056625084661760 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))) = N3.frac (-2592250705160137762137829611003) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((10265528204717481543795542149707 : Int) * 199770032945458155283125423308800 - (15450029614248707915367050758509 : Int) * 199770032945458155283125423308800) * (99885016472729077641562711654400 : Int) = (-2592250704765613185785754304401 : Int) * 199770032945458155283125423308800 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))) = N3.frac (-2592250704765613185785754304401) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (249712541181822694103906779136000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-2592250705160137762137829611003 : Int) * (249712541181822694103906779136000000000000 : Int) = (-4507996418447602405180873809941249552837 : Int) * 7500000000 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)))) = N3.frac (-4507996418447602405180873809941249552837) (249712541181822694103906779136000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (249712541181822694103906779136000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-2592250704765613185785754304401 : Int) * (249712541181822694103906779136000000000000 : Int) = (-4507996417761513141652312308781211688879 : Int) * 7500000000 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)))) = N3.frac (-4507996417761513141652312308781211688879) (249712541181822694103906779136000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (249712541181822694103906779136000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-1046090166700614423124460143260108592988323 : Int) * 249712541181822694103906779136000000000000 + (-4507996418447602405180873809941249552837 : Int) * 24971254118182269410390677913600000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1496889808545374663642547524254233548272023 : Int) * 24971254118182269410390677913600000000000000 * 249712541181822694103906779136000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) = N3.frac (-1496889808545374663642547524254233548272023) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (249712541181822694103906779136000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-1046090166617858476957540595909053580986347 : Int) * 249712541181822694103906779136000000000000 + (-4507996417761513141652312308781211688879 : Int) * 24971254118182269410390677913600000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1496889808394009791122771826787174749874247 : Int) * 24971254118182269410390677913600000000000000 * 249712541181822694103906779136000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) = N3.frac (-1496889808394009791122771826787174749874247) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((15450029614248707915367050758509 : Int) * 7990801317818326211325016932352 - (692319711407190016617549493935 : Int) * 199770032945458155283125423308800) * (99885016472729077641562711654400 : Int) = (-928981585465521250035843294933 : Int) * 199770032945458155283125423308800 * 7990801317818326211325016932352 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))) = N3.frac (-928981585465521250035843294933) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((15450029614643232491719126065111 : Int) * 199770032945458155283125423308800 - (17307992784681498356495372041773 : Int) * 199770032945458155283125423308800) * (99885016472729077641562711654400 : Int) = (-928981585019132932388122988331 : Int) * 199770032945458155283125423308800 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))) = N3.frac (-928981585019132932388122988331) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-928981585465521250035843294933 : Int) * (3121406764772783676298834739200000000000000 : Int) = (-24901258974335019670990120537974933214141 : Int) * 93750000000 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)))) = N3.frac (-24901258974335019670990120537974933214141) (3121406764772783676298834739200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-928981585019132932388122988331 : Int) * (3121406764772783676298834739200000000000000 : Int) = (-24901258962369625227467904385319053611587 : Int) * 93750000000 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)))) = N3.frac (-24901258962369625227467904385319053611587) (3121406764772783676298834739200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-1496889808545374663642547524254233548272023 : Int) * 3121406764772783676298834739200000000000000 + (-24901258974335019670990120537974933214141 : Int) * 24971254118182269410390677913600000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1696099880340054821010468488558033013985151 : Int) * 24971254118182269410390677913600000000000000 * 3121406764772783676298834739200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))))) = N3.frac (-1696099880340054821010468488558033013985151) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-1496889808394009791122771826787174749874247 : Int) * 3121406764772783676298834739200000000000000 + (-24901258962369625227467904385319053611587 : Int) * 24971254118182269410390677913600000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1696099880092966792942515061869727178766943 : Int) * 24971254118182269410390677913600000000000000 * 3121406764772783676298834739200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))))) = N3.frac (-1696099880092966792942515061869727178766943) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((17307992784681498356495372041773 : Int) * 99885016472729077641562711654400 - (8140718216104113205101909675843 : Int) * 199770032945458155283125423308800) * (199770032945458155283125423308800 : Int) = (1026556352473271946291552690087 : Int) * 199770032945458155283125423308800 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo))) = N3.frac (1026556352473271946291552690087) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((692319711407190016617549493935 : Int) * 49942508236364538820781355827200 - (4070359070352213019120311011271 : Int) * 7990801317818326211325016932352) * (199770032945458155283125423308800 : Int) = (1026556503770898338957493303291 : Int) * 7990801317818326211325016932352 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi))) = N3.frac (1026556503770898338957493303291) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (6242813529545567352597669478400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (1026556352473271946291552690087 : Int) * (6242813529545567352597669478400000000000000 : Int) = (32079886014447562870786597583121565769971 : Int) * 93750000000 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)))) = N3.frac (32079886014447562870786597583121565769971) (6242813529545567352597669478400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (6242813529545567352597669478400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (1026556503770898338957493303291 : Int) * (6242813529545567352597669478400000000000000 : Int) = (32079890742498387591164699614857918898903 : Int) * 93750000000 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)))) = N3.frac (32079890742498387591164699614857918898903) (6242813529545567352597669478400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (6242813529545567352597669478400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-1696099880340054821010468488558033013985151 : Int) * 6242813529545567352597669478400000000000000 + (32079886014447562870786597583121565769971 : Int) * 24971254118182269410390677913600000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1567780336282264569527322098225546750905267 : Int) * 24971254118182269410390677913600000000000000 * 6242813529545567352597669478400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo))))) = N3.frac (-1567780336282264569527322098225546750905267) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (6242813529545567352597669478400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-1696099880092966792942515061869727178766943 : Int) * 6242813529545567352597669478400000000000000 + (32079890742498387591164699614857918898903 : Int) * 24971254118182269410390677913600000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1567780317122973242577856263410295503171331 : Int) * 24971254118182269410390677913600000000000000 * 6242813529545567352597669478400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi))))) = N3.frac (-1567780317122973242577856263410295503171331) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (4994250823636453882078135582720 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((4070359070352213019120311011271 : Int) * 49942508236364538820781355827200 - (3224246163470202487625888417361 : Int) * 49942508236364538820781355827200) * (4994250823636453882078135582720 : Int) = (84611290688201053149442259391 : Int) * 49942508236364538820781355827200 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))) = N3.frac (84611290688201053149442259391) (4994250823636453882078135582720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((8140718216104113205101909675843 : Int) * 99885016472729077641562711654400 - (6448492325809595343754129181421 : Int) * 99885016472729077641562711654400) * (49942508236364538820781355827200 : Int) = (846112945147258930673890247211 : Int) * 99885016472729077641562711654400 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))) = N3.frac (846112945147258930673890247211) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (4994250823636453882078135582720 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (156070338238639183814941736960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (84611290688201053149442259391 : Int) * (156070338238639183814941736960000000000000 : Int) = (2644102833978079147357336921585602580203 : Int) * 93750000000 * 4994250823636453882078135582720 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo)))) = N3.frac (2644102833978079147357336921585602580203) (156070338238639183814941736960000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (846112945147258930673890247211 : Int) * (1560703382386391838149417369600000000000000 : Int) = (26441029535569803935176650581785786584263 : Int) * 93750000000 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi)))) = N3.frac (26441029535569803935176650581785786584263) (1560703382386391838149417369600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (156070338238639183814941736960000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-1567780336282264569527322098225546750905267 : Int) * 156070338238639183814941736960000000000000 + (2644102833978079147357336921585602580203 : Int) * 24971254118182269410390677913600000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1144723882845771905950148190771850338072787 : Int) * 24971254118182269410390677913600000000000000 * 156070338238639183814941736960000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))))) = N3.frac (-1144723882845771905950148190771850338072787) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-1567780317122973242577856263410295503171331 : Int) * 1560703382386391838149417369600000000000000 + (26441029535569803935176650581785786584263 : Int) * 24971254118182269410390677913600000000000000) * (24971254118182269410390677913600000000000000 : Int) = (-1144723844553856379615029854101722917823123 : Int) * 24971254118182269410390677913600000000000000 * 1560703382386391838149417369600000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))))) = N3.frac (-1144723844553856379615029854101722917823123) (24971254118182269410390677913600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-303407012443488358059008562183597 : Int) * 199770032945458155283125423308800 - (-169885560375562250589681611078769 : Int) * 199770032945458155283125423308800) * (49942508236364538820781355827200 : Int) = (-33380363016981526867331737776207 : Int) * 199770032945458155283125423308800 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo))) = N3.frac (-33380363016981526867331737776207) (49942508236364538820781355827200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-60681402488100129283574847375399 : Int) * 199770032945458155283125423308800 - (-169885560375956775166033686385371 : Int) * 39954006589091631056625084661760) * (24971254118182269410390677913600 : Int) = (-16690181508067983906480068811453 : Int) * 39954006589091631056625084661760 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi))) = N3.frac (-16690181508067983906480068811453) (24971254118182269410390677913600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-33380363016981526867331737776207 : Int) * (3121406764772783676298834739200000000000000 : Int) = (-1623500029033149042510551901897093470986579 : Int) * 187500000000 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)))) = N3.frac (-1623500029033149042510551901897093470986579) (3121406764772783676298834739200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-16690181508067983906480068811453 : Int) * (1560703382386391838149417369600000000000000 : Int) = (-811750014496012055403374179148554603426441 : Int) * 187500000000 * 24971254118182269410390677913600 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)))) = N3.frac (-811750014496012055403374179148554603426441) (1560703382386391838149417369600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 3121406764772783676298834739200000000000000 + (-1623500029033149042510551901897093470986579 : Int) * 1) * (3121406764772783676298834739200000000000000 : Int) = (-1623500029033149042510551901897093470986579 : Int) * 1 * 3121406764772783676298834739200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo))))) = N3.frac (-1623500029033149042510551901897093470986579) (3121406764772783676298834739200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 1560703382386391838149417369600000000000000 + (-811750014496012055403374179148554603426441 : Int) * 1) * (1560703382386391838149417369600000000000000 : Int) = (-811750014496012055403374179148554603426441 : Int) * 1 * 1560703382386391838149417369600000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi))))) = N3.frac (-811750014496012055403374179148554603426441) (1560703382386391838149417369600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-197523354135278285067394887325629 : Int) * 39954006589091631056625084661760 - (-60681402488100129283574847375399 : Int) * 99885016472729077641562711654400) * (199770032945458155283125423308800 : Int) = (-91639695830055923716915537774263 : Int) * 99885016472729077641562711654400 * 39954006589091631056625084661760 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo))) = N3.frac (-91639695830055923716915537774263) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (12485627059091134705195338956800 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-24690419266807332235458888709041 : Int) * 199770032945458155283125423308800 - (-303407012443488358059008562183597 : Int) * 12485627059091134705195338956800) * (199770032945458155283125423308800 : Int) = (-91639695825428957708333657161059 : Int) * 12485627059091134705195338956800 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi))) = N3.frac (-91639695825428957708333657161059) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (19977003294545815528312542330880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-91639695830055923716915537774263 : Int) * (19977003294545815528312542330880000000000000 : Int) = (-1991876383616468184519088572315181724622601 : Int) * 300000000000 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)))) = N3.frac (-1991876383616468184519088572315181724622601) (19977003294545815528312542330880000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (19977003294545815528312542330880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-91639695825428957708333657161059 : Int) * (19977003294545815528312542330880000000000000 : Int) = (-1991876383515896655589290112107929220576093 : Int) * 300000000000 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)))) = N3.frac (-1991876383515896655589290112107929220576093) (19977003294545815528312542330880000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (3121406764772783676298834739200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (19977003294545815528312542330880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-1623500029033149042510551901897093470986579 : Int) * 19977003294545815528312542330880000000000000 + (-1991876383616468184519088572315181724622601 : Int) * 3121406764772783676298834739200000000000000) * (99885016472729077641562711654400000000000000 : Int) = (-61911382847143110282933103722282899694683533 : Int) * 3121406764772783676298834739200000000000000 * 19977003294545815528312542330880000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo))))) = N3.frac (-61911382847143110282933103722282899694683533) (99885016472729077641562711654400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (1560703382386391838149417369600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (19977003294545815528312542330880000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-811750014496012055403374179148554603426441 : Int) * 19977003294545815528312542330880000000000000 + (-1991876383515896655589290112107929220576093 : Int) * 1560703382386391838149417369600000000000000) * (99885016472729077641562711654400000000000000 : Int) = (-61911382845324254823762398026047140722172689 : Int) * 1560703382386391838149417369600000000000000 * 19977003294545815528312542330880000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi))))) = N3.frac (-61911382845324254823762398026047140722172689) (99885016472729077641562711654400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (12485627059091134705195338956800 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-46240075884922237760173927905891 : Int) * 12485627059091134705195338956800 - (-24690419266807332235458888709041 : Int) * 19977003294545815528312542330880) * (99885016472729077641562711654400 : Int) = (-33677025290152530917198529857127 : Int) * 19977003294545815528312542330880 * 12485627059091134705195338956800 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo))) = N3.frac (-33677025290152530917198529857127) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (3995400658909163105662508466176 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-115600189712206963256346800938077 : Int) * 99885016472729077641562711654400 - (-197523354135278285067394887325629 : Int) * 49942508236364538820781355827200) * (3995400658909163105662508466176 : Int) = (-1347081011565425657811948582021 : Int) * 49942508236364538820781355827200 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi))) = N3.frac (-1347081011565425657811948582021) (3995400658909163105662508466176) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (49942508236364538820781355827200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-33677025290152530917198529857127 : Int) * (49942508236364538820781355827200000000000000 : Int) = (-75072103718019534464779494619784737453803 : Int) * 500000000000 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)))) = N3.frac (-75072103718019534464779494619784737453803) (49942508236364538820781355827200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (3995400658909163105662508466176 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (1997700329454581552831254233088000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-1347081011565425657811948582021 : Int) * (1997700329454581552831254233088000000000000 : Int) = (-3002884148630108249065636367410123548369 : Int) * 500000000000 * 3995400658909163105662508466176 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)))) = N3.frac (-3002884148630108249065636367410123548369) (1997700329454581552831254233088000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (49942508236364538820781355827200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-61911382847143110282933103722282899694683533 : Int) * 49942508236364538820781355827200000000000000 + (-75072103718019534464779494619784737453803 : Int) * 99885016472729077641562711654400000000000000) * (99885016472729077641562711654400000000000000 : Int) = (-62061527054579149351862662711522469169591139 : Int) * 99885016472729077641562711654400000000000000 * 49942508236364538820781355827200000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo))))) = N3.frac (-62061527054579149351862662711522469169591139) (99885016472729077641562711654400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (1997700329454581552831254233088000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-61911382845324254823762398026047140722172689 : Int) * 1997700329454581552831254233088000000000000 + (-3002884148630108249065636367410123548369 : Int) * 99885016472729077641562711654400000000000000) * (99885016472729077641562711654400000000000000 : Int) = (-62061527052755760236215679844417646899591139 : Int) * 99885016472729077641562711654400000000000000 * 1997700329454581552831254233088000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi))))) = N3.frac (-62061527052755760236215679844417646899591139) (99885016472729077641562711654400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-103023872977340774360901342519927 : Int) * 49942508236364538820781355827200 - (-115600189712206963256346800938077 : Int) * 39954006589091631056625084661760) * (199770032945458155283125423308800 : Int) = (-52718606037876018779119508847327 : Int) * 39954006589091631056625084661760 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo))) = N3.frac (-52718606037876018779119508847327) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-515119364886309347228154637293033 : Int) * 19977003294545815528312542330880 - (-46240075884922237760173927905891 : Int) * 199770032945458155283125423308800) * (199770032945458155283125423308800 : Int) = (-52718606037086969626415358234123 : Int) * 199770032945458155283125423308800 * 19977003294545815528312542330880 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi))) = N3.frac (-52718606037086969626415358234123) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-52718606037876018779119508847327 : Int) * (1 : Int) = (0 : Int) * 1 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-52718606037086969626415358234123 : Int) * (1 : Int) = (0 : Int) * 1 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-62061527054579149351862662711522469169591139 : Int) * 1 + (0 : Int) * 99885016472729077641562711654400000000000000) * (99885016472729077641562711654400000000000000 : Int) = (-62061527054579149351862662711522469169591139 : Int) * 99885016472729077641562711654400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo))))) = N3.frac (-62061527054579149351862662711522469169591139) (99885016472729077641562711654400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-62061527052755760236215679844417646899591139 : Int) * 1 + (0 : Int) * 99885016472729077641562711654400000000000000) * (99885016472729077641562711654400000000000000 : Int) = (-62061527052755760236215679844417646899591139 : Int) * 99885016472729077641562711654400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi))))) = N3.frac (-62061527052755760236215679844417646899591139) (99885016472729077641562711654400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-22200502188305908011388749088233 : Int) * 49942508236364538820781355827200 - (3224246163470202487625888417361 : Int) * 99885016472729077641562711654400) * (19977003294545815528312542330880 : Int) = (-5729798903049262597328105184591 : Int) * 99885016472729077641562711654400 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))) = N3.frac (-5729798903049262597328105184591) (19977003294545815528312542330880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (24971254118182269410390677913600 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-5550125547027161430803177858733 : Int) * 99885016472729077641562711654400 - (6448492325809595343754129181421 : Int) * 24971254118182269410390677913600) * (99885016472729077641562711654400 : Int) = (-28648994513918241066966840616353 : Int) * 24971254118182269410390677913600 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))) = N3.frac (-28648994513918241066966840616353) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (49942508236364538820781355827200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-85418302784418911147821137252003 : Int) * 49942508236364538820781355827200 - (-8049279517418692967468173559307 : Int) * 199770032945458155283125423308800) * (7990801317818326211325016932352 : Int) = (-2128847388589765571117937720591 : Int) * 199770032945458155283125423308800 * 49942508236364538820781355827200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo))) = N3.frac (-2128847388589765571117937720591) (7990801317818326211325016932352) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-85418302535597065765329511945401 : Int) * 19977003294545815528312542330880 - (-3219711807058793385918121954383 : Int) * 199770032945458155283125423308800) * (199770032945458155283125423308800 : Int) = (-53221184465009131906148292401571 : Int) * 199770032945458155283125423308800 * 19977003294545815528312542330880 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi))) = N3.frac (-53221184465009131906148292401571) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (7990801317818326211325016932352 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-5729798903049262597328105184591 : Int) * 7990801317818326211325016932352 + (-2128847388589765571117937720591 : Int) * 19977003294545815528312542330880) * (39954006589091631056625084661760 : Int) = (-22103834749047353050245898972137 : Int) * 19977003294545815528312542330880 * 7990801317818326211325016932352 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo)))) = N3.frac (-22103834749047353050245898972137) (39954006589091631056625084661760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-28648994513918241066966840616353 : Int) * 199770032945458155283125423308800 + (-53221184465009131906148292401571 : Int) * 99885016472729077641562711654400) * (199770032945458155283125423308800 : Int) = (-110519173492845614040081973634277 : Int) * 99885016472729077641562711654400 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi)))) = N3.frac (-110519173492845614040081973634277) (199770032945458155283125423308800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (595361092524105773219840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-1037274825912900000 : Int) * (157148464642155793327314923 : Int) * (595361092524105773219840000000000000000 : Int) = (-1630061463041716715181507782032192682067 : Int) * 908448932684487569 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G017082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-1630061463041716715181507782032192682067) (595361092524105773219840000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (908448932684487569 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (4762888740192846185758720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-1037274825912900000 : Int) * (1257187716482548928405104471 : Int) * (4762888740192846185758720000000000000000 : Int) = (-13040491697542722216422611860042624465759 : Int) * 908448932684487569 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G017082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-13040491697542722216422611860042624465759) (4762888740192846185758720000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-169885560375956775166033686385371 : Int) * 199770032945458155283125423308800 - (-85418302535597065765329511945401 : Int) * 199770032945458155283125423308800) * (19977003294545815528312542330880 : Int) = (-8446725784035970940070417443997 : Int) * 199770032945458155283125423308800 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo))) = N3.frac (-8446725784035970940070417443997) (19977003294545815528312542330880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-169885560375562250589681611078769 : Int) * 199770032945458155283125423308800 - (-85418302784418911147821137252003 : Int) * 199770032945458155283125423308800) * (99885016472729077641562711654400 : Int) = (-42233628795571669720930236913383 : Int) * 199770032945458155283125423308800 * 199770032945458155283125423308800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi))) = N3.frac (-42233628795571669720930236913383) (99885016472729077641562711654400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (595361092524105773219840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (19977003294545815528312542330880 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (609649758744684311777116160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-1630061463041716715181507782032192682067 : Int) * 19977003294545815528312542330880 + (-8446725784035970940070417443997 : Int) * 595361092524105773219840000000000000000) * (609649758744684311777116160000000000000000 : Int) = (-1926956552169487537319692626149506566202233 : Int) * 595361092524105773219840000000000000000 * 19977003294545815528312542330880 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)))) = N3.frac (-1926956552169487537319692626149506566202233) (609649758744684311777116160000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (4762888740192846185758720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (99885016472729077641562711654400 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (609649758744684311777116160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-13040491697542722216422611860042624465759 : Int) * 99885016472729077641562711654400 + (-42233628795571669720930236913383 : Int) * 4762888740192846185758720000000000000000) * (609649758744684311777116160000000000000000 : Int) = (-1926956550539690060651131408621240843726527 : Int) * 4762888740192846185758720000000000000000 * 99885016472729077641562711654400 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)))) = N3.frac (-1926956550539690060651131408621240843726527) (609649758744684311777116160000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (609649758744684311777116160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (609649758744684311777116160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-1926956552169487537319692626149506566202233 : Int) * 1 + (0 : Int) * 609649758744684311777116160000000000000000) * (609649758744684311777116160000000000000000 : Int) = (-1926956552169487537319692626149506566202233 : Int) * 609649758744684311777116160000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)))) + (0 : Rat)) = N3.frac (-1926956552169487537319692626149506566202233) (609649758744684311777116160000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (609649758744684311777116160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (609649758744684311777116160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-1926956550539690060651131408621240843726527 : Int) * 1 + (0 : Int) * 609649758744684311777116160000000000000000) * (609649758744684311777116160000000000000000 : Int) = (-1926956550539690060651131408621240843726527 : Int) * 609649758744684311777116160000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)))) + (0 : Rat)) = N3.frac (-1926956550539690060651131408621240843726527) (609649758744684311777116160000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (39954006589091631056625084661760 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (609649758744684311777116160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (1219299517489368623554232320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-22103834749047353050245898972137 : Int) * 609649758744684311777116160000000000000000 - (-1926956550539690060651131408621240843726527 : Int) * 39954006589091631056625084661760) * (1219299517489368623554232320000000000000000 : Int) = (3179357597263237755266926544899433591749929 : Int) * 39954006589091631056625084661760 * 609649758744684311777116160000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)))) + (0 : Rat))) = N3.frac (3179357597263237755266926544899433591749929) (1219299517489368623554232320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (199770032945458155283125423308800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (609649758744684311777116160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (1219299517489368623554232320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-110519173492845614040081973634277 : Int) * 609649758744684311777116160000000000000000 - (-1926956552169487537319692626149506566202233 : Int) * 199770032945458155283125423308800) * (1219299517489368623554232320000000000000000 : Int) = (3179357602063306043633025549941365427326341 : Int) * 199770032945458155283125423308800 * 609649758744684311777116160000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)))) + (0 : Rat))) = N3.frac (3179357602063306043633025549941365427326341) (1219299517489368623554232320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (12485627059091134705195338956800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-1144723882845771905950148190771850338072787 : Int) * (12485627059091134705195338956800000000000000 : Int) = (-1144723882845771905950148190771850338072787 : Int) * 1 * 24971254118182269410390677913600000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo)))))) = N3.frac (-1144723882845771905950148190771850338072787) (12485627059091134705195338956800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (24971254118182269410390677913600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (12485627059091134705195338956800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-1144723844553856379615029854101722917823123 : Int) * (12485627059091134705195338956800000000000000 : Int) = (-1144723844553856379615029854101722917823123 : Int) * 1 * 24971254118182269410390677913600000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi)))))) = N3.frac (-1144723844553856379615029854101722917823123) (12485627059091134705195338956800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (1219299517489368623554232320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (12485627059091134705195338956800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (312140676477278367629883473920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((3179357597263237755266926544899433591749929 : Int) * 12485627059091134705195338956800000000000000 - (-1144723844553856379615029854101722917823123 : Int) * 1219299517489368623554232320000000000000000) * (312140676477278367629883473920000000000000000 : Int) = (842533641013235274838708941846798072433559899 : Int) * 1219299517489368623554232320000000000000000 * 12485627059091134705195338956800000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))))))) = N3.frac (842533641013235274838708941846798072433559899) (312140676477278367629883473920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (1219299517489368623554232320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (12485627059091134705195338956800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (312140676477278367629883473920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((3179357602063306043633025549941365427326341 : Int) * 12485627059091134705195338956800000000000000 - (-1144723882845771905950148190771850338072787 : Int) * 1219299517489368623554232320000000000000000) * (312140676477278367629883473920000000000000000 : Int) = (842533643199350644818808245554285807847362971 : Int) * 1219299517489368623554232320000000000000000 * 12485627059091134705195338956800000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))))))) = N3.frac (842533643199350644818808245554285807847362971) (312140676477278367629883473920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (312140676477278367629883473920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((842533641013235274838708941846798072433559899 : Int) * 99885016472729077641562711654400000000000000 - (-62061527052755760236215679844417646899591139 : Int) * 312140676477278367629883473920000000000000000) * (2497125411818226941039067791360000000000000000 : Int) = (8291807304424776204615063530884825751958257667 : Int) * 312140676477278367629883473920000000000000000 * 99885016472729077641562711654400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)))))) = N3.frac (8291807304424776204615063530884825751958257667) (2497125411818226941039067791360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (312140676477278367629883473920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (99885016472729077641562711654400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((842533643199350644818808245554285807847362971 : Int) * 99885016472729077641562711654400000000000000 - (-62061527054579149351862662711522469169591139 : Int) * 312140676477278367629883473920000000000000000) * (2497125411818226941039067791360000000000000000 : Int) = (8291807321959283892347032532222348192018682243 : Int) * 312140676477278367629883473920000000000000000 * 99885016472729077641562711654400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)))))) = N3.frac (8291807321959283892347032532222348192018682243) (2497125411818226941039067791360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (91783034067 : Int) * (274877906944 : Int) = (91783034067 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G017082FS48.d.lo) = N3.frac (91783034067) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (45891517243 : Int) * (137438953472 : Int) = (45891517243 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G017082FS48.d.hi) = N3.frac (45891517243) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((8291807304424776204615063530884825751958257667 : Int) * 137438953472 - (45891517243 : Int) * 2497125411818226941039067791360000000000000000) * (2497125411818226941039067791360000000000000000 : Int) = (7458005307251274053587410485544825751958257667 : Int) * 2497125411818226941039067791360000000000000000 * 137438953472 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G017082FS48.d.hi)) = N3.frac (7458005307251274053587410485544825751958257667) (2497125411818226941039067791360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((8291807321959283892347032532222348192018682243 : Int) * 274877906944 - (91783034067 : Int) * 2497125411818226941039067791360000000000000000) * (2497125411818226941039067791360000000000000000 : Int) = (7458005328592182769267382400992348192018682243 : Int) * 2497125411818226941039067791360000000000000000 * 274877906944 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G017082FS48.d.lo)) = N3.frac (7458005328592182769267382400992348192018682243) (2497125411818226941039067791360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G017082D.lo = N3.frac (7458005307251274053587410485544825751958257667) (2497125411818226941039067791360000000000000000) := by simp only [q11EdgeS005G017082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G017082D.hi = N3.frac (7458005328592182769267382400992348192018682243) (2497125411818226941039067791360000000000000000) := by simp only [q11EdgeS005G017082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (7458005307251274053587410485544825751958257667 : Int) * 2497125411818226941039067791360000000000000000 = (7458005307251274053587410485544825751958257667 : Int) * 2497125411818226941039067791360000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.lo)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G017082FS48.d.hi)) = q11EdgeS005G017082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (2497125411818226941039067791360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (7458005328592182769267382400992348192018682243 : Int) * 2497125411818226941039067791360000000000000000 = (7458005328592182769267382400992348192018682243 : Int) * 2497125411818226941039067791360000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E2.l.hi) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E2.a.hi)))) - (((q11EdgeS005G017082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * q11EdgeS005G017082E0.l.lo) + (q11EdgeS005G017082Yp * q11EdgeS005G017082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 0 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 5 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 6 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 7 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082PE.getD 8 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 0 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 1 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 2 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 4 dflt).l.hi) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G017082Xp * (q11EdgeS005G017082FE.getD 3 dflt).l.lo) + (q11EdgeS005G017082Yp * (q11EdgeS005G017082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G017082FS48.d.lo)) = q11EdgeS005G017082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G017082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G017082C q11LiteralS005G017082S = q11EdgeS005G017082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G017082C q11LiteralS005G017082S q11EdgeS005G017082X q11EdgeS005G017082Y q11EdgeS005G017082PE q11EdgeS005G017082FE q11EdgeS005G017082E0 q11EdgeS005G017082E2 q11LiteralS005G017082FS48 q11EdgeS005G017082W
    q11EdgeS005G017082X_exact q11EdgeS005G017082Y_exact q11EdgeS005G017082PE_exact q11EdgeS005G017082FE_exact q11EdgeS005G017082E0_exact q11EdgeS005G017082E2_exact q11LiteralS005G017082FS48_exact q11EdgeS005G017082WCore_exact
theorem q11EdgeS005G017082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G017082C q11LiteralS005G017082S = (q11EdgeS005G017082W, q11EdgeS005G017082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G017082C q11LiteralS005G017082S q11EdgeS005G017082X q11EdgeS005G017082Y q11EdgeS005G017082Xp q11EdgeS005G017082Yp q11EdgeS005G017082PE q11EdgeS005G017082FE q11EdgeS005G017082E0 q11EdgeS005G017082E2 q11LiteralS005G017082FS48 q11EdgeS005G017082W q11EdgeS005G017082D
    q11EdgeS005G017082X_exact q11EdgeS005G017082Y_exact q11EdgeS005G017082Xp_exact q11EdgeS005G017082Yp_exact q11EdgeS005G017082PE_exact q11EdgeS005G017082FE_exact q11EdgeS005G017082E0_exact q11EdgeS005G017082E2_exact q11LiteralS005G017082FS48_exact q11EdgeS005G017082WCore_exact q11EdgeS005G017082DCore_exact
def q11EdgeS005G017082TAtanMagnitude : Rat := ((811448663 : Rat) / 500000000)
def q11EdgeS005G017082TAtanReduced : Rat := ((500000000 : Rat) / 811448663)
def q11EdgeS005G017082TAtanRatio : Rat := ((188551337 : Rat) / 2122897326)
def q11EdgeS005G017082TAtanDown : Rat := ((97656342077 : Rat) / 1099511627776)
def q11EdgeS005G017082TAtanUp : Rat := ((48828171039 : Rat) / 549755813888)
def q11EdgeS005G017082TAtanIndex : Nat := 2
theorem q11EdgeS005G017082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G017082T = q11EdgeS005G017082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G017082T = N3.frac (811448663) (500000000) := by simp only [q11LiteralS005G017082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 500000000 ≤ (811448663 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G017082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G017082TAtanMagnitude = N3.frac (811448663) (500000000) := by simp only [q11EdgeS005G017082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (811448663 : Int) * 500000000 = (811448663 : Int) * 500000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G017082T = q11EdgeS005G017082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G017082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G017082TAtanMagnitude = q11EdgeS005G017082TAtanReduced := by
  have hBridge1 : q11EdgeS005G017082TAtanMagnitude = N3.frac (811448663) (500000000) := by simp only [q11EdgeS005G017082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G017082TAtanReduced = N3.frac (500000000) (811448663) := by simp only [q11EdgeS005G017082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (500000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 500000000 < (811448663 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G017082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 500000000 * (811448663 : Int) = (500000000 : Int) * 1 * (811448663 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G017082TAtanMagnitude) = N3.frac (500000000) (811448663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G017082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G017082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G017082TAtanMagnitude) = N3.frac (500000000) (811448663) := hBridge14.trans hBridge13
  have hInt16 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (500000000 : Int) * 811448663 = (500000000 : Int) * 811448663 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G017082TAtanMagnitude) = q11EdgeS005G017082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G017082TAtanIndex_exact : atIdx q11EdgeS005G017082TAtanReduced = q11EdgeS005G017082TAtanIndex := by
  have hBridge1 : q11EdgeS005G017082TAtanReduced = N3.frac (500000000) (811448663) := by simp only [q11EdgeS005G017082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (811448663 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 811448663 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (811448663 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 811448663 ≤ (500000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G017082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (811448663 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (500000000 : Int) * 8 < (5 : Int) * 811448663 := by decide +kernel
  have hBridge37 : q11EdgeS005G017082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS005G017082TAtanIndex]
theorem q11EdgeS005G017082TAtanRatio_exact : (q11EdgeS005G017082TAtanReduced - (q11EdgeS005G017082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G017082TAtanReduced * ((q11EdgeS005G017082TAtanIndex : Rat) / 4)) = q11EdgeS005G017082TAtanRatio := by
  have hBridge1 : q11EdgeS005G017082TAtanReduced = N3.frac (500000000) (811448663) := by simp only [q11EdgeS005G017082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G017082TAtanRatio = N3.frac (188551337) (2122897326) := by simp only [q11EdgeS005G017082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS005G017082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G017082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G017082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G017082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1622897326 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((500000000 : Int) * 2 - (1 : Int) * 811448663) * (1622897326 : Int) = (188551337 : Int) * 811448663 * 2 := by decide +kernel
  have hBridge18 : (q11EdgeS005G017082TAtanReduced - ((q11EdgeS005G017082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (188551337) (1622897326) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (500000000 : Int) * (1 : Int) * (811448663 : Int) = (250000000 : Int) * 811448663 * 2 := by decide +kernel
  have hBridge23 : (q11EdgeS005G017082TAtanReduced * ((q11EdgeS005G017082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (250000000) (811448663) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 811448663 + (250000000 : Int) * 1) * (811448663 : Int) = (1061448663 : Int) * 1 * 811448663 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G017082TAtanReduced * ((q11EdgeS005G017082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1061448663) (811448663) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1622897326 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (811448663 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2122897326 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1061448663 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (188551337 : Int) * 811448663 * (2122897326 : Int) = (188551337 : Int) * 1622897326 * (1061448663 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G017082TAtanReduced - ((q11EdgeS005G017082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082TAtanReduced * ((q11EdgeS005G017082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (188551337) (2122897326) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (2122897326 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2122897326 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (188551337 : Int) * 2122897326 = (188551337 : Int) * 2122897326 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G017082TAtanReduced - ((q11EdgeS005G017082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G017082TAtanReduced * ((q11EdgeS005G017082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G017082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G017082TAtanDown_exact : rdn q11EdgeS005G017082TAtanRatio = q11EdgeS005G017082TAtanDown := by
  have hBridge1 : q11EdgeS005G017082TAtanRatio = N3.frac (188551337) (2122897326) := by simp only [q11EdgeS005G017082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (2122897326 : Nat) := by decide +kernel
  have hInt3 : (97656342077 : Int) * 2122897326 ≤ (188551337 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (188551337 : Int) * 1099511627776 < ((97656342077 : Int)+1) * 2122897326 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G017082TAtanRatio * (1099511627776 : Rat)⌋ = (97656342077 : Int) := N3.floor_mul (97656342077 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G017082TAtanRatio) = N3.frac (97656342077) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (97656342077 : Int) * 1099511627776 = (97656342077 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G017082TAtanRatio) = q11EdgeS005G017082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G017082TAtanUp_exact : rup q11EdgeS005G017082TAtanRatio = q11EdgeS005G017082TAtanUp := by
  have hBridge1 : q11EdgeS005G017082TAtanRatio = N3.frac (188551337) (2122897326) := by simp only [q11EdgeS005G017082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G017082TAtanRatio) = N3.frac (-188551337) (2122897326) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (188551337) (2122897326))
  have hInt3 : 0 < (2122897326 : Nat) := by decide +kernel
  have hInt4 : (-97656342078 : Int) * 2122897326 ≤ (-188551337 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-188551337 : Int) * 1099511627776 < ((-97656342078 : Int)+1) * 2122897326 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G017082TAtanRatio) * (1099511627776 : Rat)⌋ = (-97656342078 : Int) := N3.floor_mul (-97656342078 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G017082TAtanRatio) = N3.frac (97656342078) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G017082TAtanUp = N3.frac (48828171039) (549755813888) := by simp only [q11EdgeS005G017082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (97656342078 : Int) * 549755813888 = (48828171039 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G017082TAtanRatio) = q11EdgeS005G017082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G017082TAtanH0 : Rat := ((1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G017082TAtanH1 : Rat := ((350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G017082TAtanH2 : Rat := ((173938252567456340525128890735384942386887948090497535654888119785046548059 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G017082TAtanH3 : Rat := ((143806640701380227708066972430704786110647757084399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G017082TAtanH4 : Rat := ((13212353165430180555702575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G017082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G017082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G017082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G017082TAtanP1 : Rat := ((9536761147860040673929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G017082TAtanP2 : Rat := ((90949813191332760577671236033938248500297041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G017082TAtanP3 : Rat := ((867366644848230886856178801176845034882890518924031367698324544089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G017082TAtanP4 : Rat := ((8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G017082TAtanP5 : Rat := ((78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G017082TAtanP6 : Rat := ((752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G017082TAtanH6_exact : hsum (-q11EdgeS005G017082TAtanDown ^ 2) 6 0 = q11EdgeS005G017082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G017082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G017082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G017082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G017082TAtanH5_exact : hsum (-q11EdgeS005G017082TAtanDown ^ 2) 5 1 = q11EdgeS005G017082TAtanH5 := by
  have hBridge1 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (-9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G017082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-9536761147860040673929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH6)) = q11EdgeS005G017082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G017082TAtanDown ^ 2) 5 0 q11EdgeS005G017082TAtanH6 q11EdgeS005G017082TAtanH5
    q11EdgeS005G017082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_d3dd630bf8adb470 : q11EdgeS005G017082TAtanH4 = N3.frac (13212353165430180555702575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanH4_exact : hsum (-q11EdgeS005G017082TAtanDown ^ 2) 4 2 = q11EdgeS005G017082TAtanH4 := by
  have hBridge1 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (-9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G017082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-9536761147860040673929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9536761147860040673929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH5) = N3.frac (-9536761147860040673929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9536761147860040673929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13212353165430180555702575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH5)) = N3.frac (13212353165430180555702575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082TAtanH4 = N3.frac (13212353165430180555702575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d3dd630bf8adb470
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13212353165430180555702575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13212353165430180555702575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH5)) = q11EdgeS005G017082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G017082TAtanDown ^ 2) 4 1 q11EdgeS005G017082TAtanH5 q11EdgeS005G017082TAtanH4
    q11EdgeS005G017082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_7502eb15bdfeb752 : q11EdgeS005G017082TAtanH3 = N3.frac (143806640701380227708066972430704786110647757084399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanH3_exact : hsum (-q11EdgeS005G017082TAtanDown ^ 2) 3 3 = q11EdgeS005G017082TAtanH3 := by
  have hBridge1 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (-9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082TAtanH4 = N3.frac (13212353165430180555702575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d3dd630bf8adb470
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-9536761147860040673929 : Int) * (13212353165430180555702575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-126003056339880170585403715458176119327080667175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH4) = N3.frac (-126003056339880170585403715458176119327080667175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-126003056339880170585403715458176119327080667175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143806640701380227708066972430704786110647757084399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH4)) = N3.frac (143806640701380227708066972430704786110647757084399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082TAtanH3 = N3.frac (143806640701380227708066972430704786110647757084399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7502eb15bdfeb752
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (143806640701380227708066972430704786110647757084399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143806640701380227708066972430704786110647757084399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH4)) = q11EdgeS005G017082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G017082TAtanDown ^ 2) 3 2 q11EdgeS005G017082TAtanH4 q11EdgeS005G017082TAtanH3
    q11EdgeS005G017082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_adb801bf865fe8c5 : q11EdgeS005G017082TAtanH2 = N3.frac (173938252567456340525128890735384942386887948090497535654888119785046548059) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanH2_exact : hsum (-q11EdgeS005G017082TAtanDown ^ 2) 2 4 = q11EdgeS005G017082TAtanH2 := by
  have hBridge1 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (-9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082TAtanH3 = N3.frac (143806640701380227708066972430704786110647757084399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7502eb15bdfeb752
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-9536761147860040673929 : Int) * (143806640701380227708066972430704786110647757084399 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-195921369120741620723512367632798136006591540037748239830178828584561953 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH3) = N3.frac (-195921369120741620723512367632798136006591540037748239830178828584561953) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-195921369120741620723512367632798136006591540037748239830178828584561953 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173938252567456340525128890735384942386887948090497535654888119785046548059 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH3)) = N3.frac (173938252567456340525128890735384942386887948090497535654888119785046548059) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082TAtanH2 = N3.frac (173938252567456340525128890735384942386887948090497535654888119785046548059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adb801bf865fe8c5
  have hInt23 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (173938252567456340525128890735384942386887948090497535654888119785046548059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173938252567456340525128890735384942386887948090497535654888119785046548059 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH3)) = q11EdgeS005G017082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G017082TAtanDown ^ 2) 2 3 q11EdgeS005G017082TAtanH3 q11EdgeS005G017082TAtanH2
    q11EdgeS005G017082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_989ea066ed85eb48 : q11EdgeS005G017082TAtanH1 = N3.frac (350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanH1_exact : hsum (-q11EdgeS005G017082TAtanDown ^ 2) 1 5 = q11EdgeS005G017082TAtanH1 := by
  have hBridge1 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (-9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082TAtanH2 = N3.frac (173938252567456340525128890735384942386887948090497535654888119785046548059) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_adb801bf865fe8c5
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-9536761147860040673929 : Int) * (173938252567456340525128890735384942386887948090497535654888119785046548059 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1658807569211984596898998547970943341591755095849667686661543690643457596018566575482297446853811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH2) = N3.frac (-1658807569211984596898998547970943341591755095849667686661543690643457596018566575482297446853811) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1658807569211984596898998547970943341591755095849667686661543690643457596018566575482297446853811 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH2)) = N3.frac (350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082TAtanH1 = N3.frac (350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_989ea066ed85eb48
  have hInt23 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH2)) = q11EdgeS005G017082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G017082TAtanDown ^ 2) 1 4 q11EdgeS005G017082TAtanH2 q11EdgeS005G017082TAtanH1
    q11EdgeS005G017082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_1086e431cf04f763 : q11EdgeS005G017082TAtanH0 = N3.frac (1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanH0_exact : hsum (-q11EdgeS005G017082TAtanDown ^ 2) 0 6 = q11EdgeS005G017082TAtanH0 := by
  have hBridge1 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (-9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G017082TAtanH1 = N3.frac (350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_989ea066ed85eb48
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-9536761147860040673929 : Int) * (350779053357738178998279582970005155567854491092998039354600321600022797157787124178306446897681229 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3345296047545201610719289900504521640678289738192343328672360664328408411043970016409884127062054516070176878496572978741 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH1) = N3.frac (-3345296047545201610719289900504521640678289738192343328672360664328408411043970016409884127062054516070176878496572978741) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3345296047545201610719289900504521640678289738192343328672360664328408411043970016409884127062054516070176878496572978741 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH1)) = N3.frac (1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G017082TAtanH0 = N3.frac (1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1086e431cf04f763
  have hInt23 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G017082TAtanDown ^ 2)) * q11EdgeS005G017082TAtanH1)) = q11EdgeS005G017082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G017082TAtanDown ^ 2) 0 5 q11EdgeS005G017082TAtanH1 q11EdgeS005G017082TAtanH0
    q11EdgeS005G017082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G017082TAtanP0_exact : (q11EdgeS005G017082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G017082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G017082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G017082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_274ebd17e9c3187a : q11EdgeS005G017082TAtanP1 = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanP1_exact : (q11EdgeS005G017082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G017082TAtanP1 := by
  have hBridge1 : q11EdgeS005G017082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G017082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge9 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (9536761147860040673929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G017082TAtanP0 * (q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G017082TAtanP1 = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_274ebd17e9c3187a
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9536761147860040673929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9536761147860040673929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082TAtanP0 * (q11EdgeS005G017082TAtanDown ^ 2)) = q11EdgeS005G017082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082TAtanDown ^ 2) 0 q11EdgeS005G017082TAtanP0 q11EdgeS005G017082TAtanP1 q11EdgeS005G017082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_e20241d945186138 : q11EdgeS005G017082TAtanP2 = N3.frac (90949813191332760577671236033938248500297041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanP2_exact : (q11EdgeS005G017082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G017082TAtanP2 := by
  have hBridge1 : q11EdgeS005G017082TAtanP1 = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_274ebd17e9c3187a
  have hBridge2 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge9 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (9536761147860040673929 : Int) * (9536761147860040673929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (90949813191332760577671236033938248500297041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G017082TAtanP1 * (q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (90949813191332760577671236033938248500297041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G017082TAtanP2 = N3.frac (90949813191332760577671236033938248500297041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e20241d945186138
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90949813191332760577671236033938248500297041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (90949813191332760577671236033938248500297041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082TAtanP1 * (q11EdgeS005G017082TAtanDown ^ 2)) = q11EdgeS005G017082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082TAtanDown ^ 2) 1 q11EdgeS005G017082TAtanP1 q11EdgeS005G017082TAtanP2 q11EdgeS005G017082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_77b5b6463f5bcc61 : q11EdgeS005G017082TAtanP3 = N3.frac (867366644848230886856178801176845034882890518924031367698324544089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanP3_exact : (q11EdgeS005G017082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G017082TAtanP3 := by
  have hBridge1 : q11EdgeS005G017082TAtanP2 = N3.frac (90949813191332760577671236033938248500297041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e20241d945186138
  have hBridge2 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge9 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (90949813191332760577671236033938248500297041 : Int) * (9536761147860040673929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (867366644848230886856178801176845034882890518924031367698324544089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G017082TAtanP2 * (q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (867366644848230886856178801176845034882890518924031367698324544089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G017082TAtanP3 = N3.frac (867366644848230886856178801176845034882890518924031367698324544089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77b5b6463f5bcc61
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (867366644848230886856178801176845034882890518924031367698324544089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (867366644848230886856178801176845034882890518924031367698324544089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082TAtanP2 * (q11EdgeS005G017082TAtanDown ^ 2)) = q11EdgeS005G017082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082TAtanDown ^ 2) 2 q11EdgeS005G017082TAtanP2 q11EdgeS005G017082TAtanP3 q11EdgeS005G017082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_67be92cd44a75919 : q11EdgeS005G017082TAtanP4 = N3.frac (8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanP4_exact : (q11EdgeS005G017082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G017082TAtanP4 := by
  have hBridge1 : q11EdgeS005G017082TAtanP3 = N3.frac (867366644848230886856178801176845034882890518924031367698324544089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_77b5b6463f5bcc61
  have hBridge2 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge9 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (867366644848230886856178801176845034882890518924031367698324544089 : Int) * (9536761147860040673929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G017082TAtanP3 * (q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G017082TAtanP4 = N3.frac (8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67be92cd44a75919
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082TAtanP3 * (q11EdgeS005G017082TAtanDown ^ 2)) = q11EdgeS005G017082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082TAtanDown ^ 2) 3 q11EdgeS005G017082TAtanP3 q11EdgeS005G017082TAtanP4 q11EdgeS005G017082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_aeac0326b4c06f4d : q11EdgeS005G017082TAtanP5 = N3.frac (78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanP5_exact : (q11EdgeS005G017082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G017082TAtanP5 := by
  have hBridge1 : q11EdgeS005G017082TAtanP4 = N3.frac (8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_67be92cd44a75919
  have hBridge2 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge9 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (8271868519538326627234167055803554968972867098040049267561600794493266352545465233355681 : Int) * (9536761147860040673929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G017082TAtanP4 * (q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G017082TAtanP5 = N3.frac (78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aeac0326b4c06f4d
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082TAtanP4 * (q11EdgeS005G017082TAtanDown ^ 2)) = q11EdgeS005G017082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082TAtanDown ^ 2) 4 q11EdgeS005G017082TAtanP4 q11EdgeS005G017082TAtanP5 q11EdgeS005G017082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_27172b3d1d6764e2 : q11EdgeS005G017082TAtanP6 = N3.frac (752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanP6_exact : (q11EdgeS005G017082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G017082TAtanP6 := by
  have hBridge1 : q11EdgeS005G017082TAtanP5 = N3.frac (78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aeac0326b4c06f4d
  have hBridge2 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (97656342077 : Int) * (97656342077 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9536761147860040673929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G017082TAtanDown ^ 2) = (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanDown) := pow_two q11EdgeS005G017082TAtanDown
  have hBridge9 : (q11EdgeS005G017082TAtanDown ^ 2) = N3.frac (9536761147860040673929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (78886834317339667132198178385126122492547488603932403008760996373153756089896048014401448616434166137400740649 : Int) * (9536761147860040673929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G017082TAtanP5 * (q11EdgeS005G017082TAtanDown ^ 2)) = N3.frac (752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G017082TAtanP6 = N3.frac (752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27172b3d1d6764e2
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G017082TAtanP5 * (q11EdgeS005G017082TAtanDown ^ 2)) = q11EdgeS005G017082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G017082TAtanDown ^ 2) 5 q11EdgeS005G017082TAtanP5 q11EdgeS005G017082TAtanP6 q11EdgeS005G017082TAtanP5_exact hBridge19
def q11EdgeS005G017082TAtanSeries : QI := ⟨((1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789 : Rat) / (6435 * 2 ^ 520)), ((1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G017082TAtanShifted : QI := ⟨((1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709 : Rat) / (613689422607421875 * 2 ^ 520)), ((232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS005G017082TAtanPositive : QI := ⟨((429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593 : Rat) / (122737884521484375 * 2 ^ 520)), ((2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G017082TAtanValue : QI := ⟨((34997566549 : Rat) / 34359738368), ((559961064785 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_bedac947448b16c0 : q11EdgeS005G017082TAtanSeries.lo = N3.frac (1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_67d08798dc723bc4 : q11EdgeS005G017082TAtanSeries.hi = N3.frac (1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G017082TAtanSeries_exact : atser q11EdgeS005G017082TAtanRatio = q11EdgeS005G017082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G017082TAtanRatio q11EdgeS005G017082TAtanDown q11EdgeS005G017082TAtanUp q11EdgeS005G017082TAtanH0 q11EdgeS005G017082TAtanP6 q11EdgeS005G017082TAtanSeries
    q11EdgeS005G017082TAtanDown_exact q11EdgeS005G017082TAtanUp_exact q11EdgeS005G017082TAtanH0_exact q11EdgeS005G017082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G017082TAtanSeries.lo = N3.frac (1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bedac947448b16c0
      have hBridge3 : q11EdgeS005G017082TAtanSeries.hi = N3.frac (1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67d08798dc723bc4
      have hBridge4 : q11EdgeS005G017082TAtanDown = N3.frac (97656342077) (1099511627776) := by simp only [q11EdgeS005G017082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G017082TAtanUp = N3.frac (48828171039) (549755813888) := by simp only [q11EdgeS005G017082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G017082TAtanH0 = N3.frac (1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1086e431cf04f763
      have hBridge7 : q11EdgeS005G017082TAtanP6 = N3.frac (752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_27172b3d1d6764e2
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (97656342077 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G017082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt15 : (97656342077 : Int) * (1274868393605474550268960700240986356152526077712273295522504020823292164487292421325264565746606172044701893248013436242379 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (124498983949091702060983358498003219932320840232732846528857765109127350784484780016469646115077429238996922622517536730377993108281183 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanH0) = N3.frac (124498983949091702060983358498003219932320840232732846528857765109127350784484780016469646115077429238996922622517536730377993108281183) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (97656342077 : Int) * (752324896595277092058670672298226259755219717668560959807260242063715889547291951123282116667585825468138351860078048203109704839921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (73469297454952032324683363327843151382999995034936349999265254187136063339370691447884002784266384669672937553610771115241376511005827701655917 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanP6) = N3.frac (73469297454952032324683363327843151382999995034936349999265254187136063339370691447884002784266384669672937553610771115241376511005827701655917) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (73469297454952032324683363327843151382999995034936349999265254187136063339370691447884002784266384669672937553610771115241376511005827701655917 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (73469297454952032324683363327843151382999995034936349999265254187136063339370691447884002784266384669672937553610771115241376511005827701655917 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (73469297454952032324683363327843151382999995034936349999265254187136063339370691447884002784266384669672937553610771115241376511005827701655917) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt35 : ((124498983949091702060983358498003219932320840232732846528857765109127350784484780016469646115077429238996922622517536730377993108281183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (73469297454952032324683363327843151382999995034936349999265254187136063339370691447884002784266384669672937553610771115241376511005827701655917 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanH0) - ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt40 : ((124498983949091702060983358498003219932320840232732846528857765109127350784484780016469646115077429238996922622517536730377993108281183 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (73469297454952032324683363327843151382999995034936349999265254187136063339370691447884002784266384669672937553610771115241376511005827701655917 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1956630470754011590997597941188390754769860125429927782336894209800630483809789969512473423451122641675580565543395415775212261808585245599118903352175710599619 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanH0) + ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1956630470754011590997597941188390754769860125429927782336894209800630483809789969512473423451122641675580565543395415775212261808585245599118903352175710599619) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((48828171039 : Int) * 1099511627776 - (97656342077 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G017082TAtanUp - q11EdgeS005G017082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt50 : ((1956630470754011590997597941188390754769860125429927782336894209800630483809789969512473423451122641675580565543395415775212261808585245599118903352175710599619 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanH0) + ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G017082TAtanUp - q11EdgeS005G017082TAtanDown)) = N3.frac (1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt54 : (1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanH0) - ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G017082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt58 : (1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanH0) + ((q11EdgeS005G017082TAtanDown * q11EdgeS005G017082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G017082TAtanUp - q11EdgeS005G017082TAtanDown)) = q11EdgeS005G017082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_f2de65e3a9646171 : q11EdgeS005G017082TAtanShifted.lo = N3.frac (1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_443d0e8c29475bee : q11EdgeS005G017082TAtanShifted.hi = N3.frac (232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G017082TAtanShifted_exact : atanS q11EdgeS005G017082TAtanReduced = q11EdgeS005G017082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G017082TAtanReduced q11EdgeS005G017082TAtanRatio q11EdgeS005G017082TAtanIndex q11EdgeS005G017082TAtanSeries q11EdgeS005G017082TAtanShifted
    q11EdgeS005G017082TAtanIndex_exact q11EdgeS005G017082TAtanRatio_exact q11EdgeS005G017082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G017082TAtanShifted.lo = N3.frac (1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2de65e3a9646171
      have hBridge3 : q11EdgeS005G017082TAtanShifted.hi = N3.frac (232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_443d0e8c29475bee
      have hInt4 : (10 : Int)^21 = 1000000000000000000000 := by decide +kernel
      have hBridge5 : (1000000000000000000000 : Rat) = N3.frac (1000000000000000000000) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1000000000000000000000 : Int)
      have hBridge6 : ((10 : Rat)^21) = (1000000000000000000000 : Rat) := by exact_mod_cast hInt4
      have hBridge7 : ((10 : Rat)^21) = N3.frac (1000000000000000000000) (1) := hBridge6.trans hBridge5
      have hBridge8 : (463647609000806116214 : Rat) = N3.frac (463647609000806116214) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (463647609000806116214 : Int)
      have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt11 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (463647609000806116214 : Int) * 1 * (500000000000000000000 : Int) = (231823804500403058107 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge14 : ((463647609000806116214 : Rat) / ((10 : Rat)^21)) = N3.frac (231823804500403058107) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge8 hBridge7).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
      have hBridge15 : (463647609000806116215 : Rat) = N3.frac (463647609000806116215) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (463647609000806116215 : Int)
      have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt19 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt20 : (463647609000806116215 : Int) * 1 * (200000000000000000000 : Int) = (92729521800161223243 : Int) * 1 * (1000000000000000000000 : Int) := by decide +kernel
      have hBridge21 : ((463647609000806116215 : Rat) / ((10 : Rat)^21)) = N3.frac (92729521800161223243) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge15 hBridge7).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
      have hBridge22 : q11EdgeS005G017082TAtanSeries.lo = N3.frac (1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bedac947448b16c0
      have hBridge23 : q11EdgeS005G017082TAtanSeries.hi = N3.frac (1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67d08798dc723bc4
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt27 : ((231823804500403058107 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1956630470753938856393117538676389318240165560710058612341809622814131211208144704809767446466589236512824141822572439567034187145181156636373007582751071241789 : Int) * 500000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709 : Int) * 500000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G017082TAtanSeries.lo) = N3.frac (1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
      have hInt32 : ((92729521800161223243 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1956630470774100042918881351197331332943579150607420011384943299156409158844979236651778615216596811448794136377808902076978513426917453322615123468121687882179 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G017082TAtanSeries.hi) = N3.frac (232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt35 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt36 : (1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G017082TAtanSeries.lo) = q11EdgeS005G017082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
      have hInt39 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
      have hInt40 : (232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G017082TAtanSeries.hi) = q11EdgeS005G017082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G017082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_5e54530431909f77 : q11EdgeS005G017082TAtanPositive.lo = N3.frac (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e14c767fb4098d02 : q11EdgeS005G017082TAtanPositive.hi = N3.frac (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G017082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G017082TAtanPositive_exact : atanP q11EdgeS005G017082TAtanMagnitude = q11EdgeS005G017082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G017082TAtanMagnitude q11EdgeS005G017082TAtanReduced q11EdgeS005G017082TAtanShifted q11EdgeS005G017082TAtanPositive q11EdgeS005G017082TAtanReduced_exact q11EdgeS005G017082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G017082TAtanMagnitude = N3.frac (811448663) (500000000) := by simp only [q11EdgeS005G017082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082TAtanShifted.lo = N3.frac (1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2de65e3a9646171
  have hBridge3 : q11EdgeS005G017082TAtanShifted.hi = N3.frac (232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_443d0e8c29475bee
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 500000000 < (811448663 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G017082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) - (232647719614199201801329302276906150965127019036875120363485132959557146503627134831863921923667342087651532740537692137808229946605467965653890321573813049013868221415192183 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593 : Int) * 100000000000000000000 * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082TAtanShifted.hi) = N3.frac (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1163238598069073288426750414297394271493824348446093800429667592476800984365253935685242322522066193729533228831104074574864993005843198063916981602665846313694127776232353709 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082TAtanShifted.lo) = N3.frac (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G017082TAtanPositive.lo = N3.frac (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e54530431909f77
  have hBridge46 : q11EdgeS005G017082TAtanPositive.hi = N3.frac (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e14c767fb4098d02
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G017082TAtanShifted.hi) = q11EdgeS005G017082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G017082TAtanShifted.lo) = q11EdgeS005G017082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G017082TAtanValue_exact : atanI q11LiteralS005G017082T = q11EdgeS005G017082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G017082T q11EdgeS005G017082TAtanMagnitude q11EdgeS005G017082TAtanPositive q11EdgeS005G017082TAtanValue q11EdgeS005G017082TAtanMagnitude_exact q11EdgeS005G017082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G017082T = N3.frac (811448663) (500000000) := by simp only [q11LiteralS005G017082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G017082TAtanPositive.lo = N3.frac (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e54530431909f77
  have hBridge3 : q11EdgeS005G017082TAtanPositive.hi = N3.frac (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e14c767fb4098d02
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 500000000 ≤ (811448663 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G017082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt10 : (1119922129568 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8289809525388043214931747998913183020186622367868601016536813408855131065535365925166813115189990448670308965659658790671238865514680594505100650342170102011596069475975168 rfl
  have hInt11 : (429105794056100710483612658519248090661428204218322781290451504945374772187364340956953390867758010811967805145115253416769747637958306188834788877815185355085700913788979593 : Int) * 1099511627776 < ((1119922129568 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 412995561710845415455765765982798827870095208957873837389962785665117288531746249288310047767153874576648807281557322348215022051940769491458280850410521097988403930524024831 rfl
  have hBridge12 : (rdn q11EdgeS005G017082TAtanPositive.lo) = N3.frac (1119922129568) 1099511627776 := root129_rdn_cert (1119922129568 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : ((1119922129570 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 49075837585949399102125558275858047211547357192645052489190290120167976101583001057335784611650799429616934439627284543536134004163135396757360058715360200714298463119998975 rfl
  have hInt15 : (2145528970282426273008491523964282773105719205679438508112272642831002170049865933235693551924992611148900382119219249823657872823156097236998570917215531958952802437307322451 : Int) * 1099511627776 ≤ (1119922129570 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2057351018595217894251362011632702007239861799436067139543307705249694121884825075010048519800068525696978646796457621150895170583114115033059547445048095799285701536880001024 rfl
  have hBridge16 : (rup q11EdgeS005G017082TAtanPositive.hi) = N3.frac (1119922129570) 1099511627776 := root129_rup_cert (1119922129570 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G017082TAtanValue.lo = N3.frac (34997566549) (34359738368) := by simp only [q11EdgeS005G017082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G017082TAtanValue.hi = N3.frac (559961064785) (549755813888) := by simp only [q11EdgeS005G017082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1119922129568 : Int) * 34359738368 = (34997566549 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G017082TAtanPositive.lo) = q11EdgeS005G017082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1119922129570 : Int) * 549755813888 = (559961064785 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G017082TAtanPositive.hi) = q11EdgeS005G017082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G017082T : QI := ⟨((34997566549 : Rat) / 17179869184), ((559961064785 : Rat) / 274877906944)⟩
theorem q11EdgeS005G017082T_exact : smul 2 (atanI q11LiteralS005G017082T) = q11EdgeS005G017082T := by
  exact q11TFromAtan082_exact q11LiteralS005G017082T q11EdgeS005G017082TAtanValue q11EdgeS005G017082T q11EdgeS005G017082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G017082TAtanValue.lo = N3.frac (34997566549) (34359738368) := by simp only [q11EdgeS005G017082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G017082TAtanValue.hi = N3.frac (559961064785) (549755813888) := by simp only [q11EdgeS005G017082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G017082T.lo = N3.frac (34997566549) (17179869184) := by simp only [q11EdgeS005G017082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G017082T.hi = N3.frac (559961064785) (274877906944) := by simp only [q11EdgeS005G017082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (34997566549 : Int) * (17179869184 : Int) = (34997566549 : Int) * 1 * 34359738368 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G017082TAtanValue.lo) = N3.frac (34997566549) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (34997566549 : Int) * 17179869184 = (34997566549 : Int) * 17179869184 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G017082TAtanValue.lo) = q11EdgeS005G017082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (559961064785 : Int) * (274877906944 : Int) = (559961064785 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G017082TAtanValue.hi) = N3.frac (559961064785) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (559961064785 : Int) * 274877906944 = (559961064785 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G017082TAtanValue.hi) = q11EdgeS005G017082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
