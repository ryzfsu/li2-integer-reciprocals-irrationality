/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G006.Edges08_08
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

def q11EdgeS005G006082PE : List EV := [q11EdgeS005G006082P00, q11EdgeS005G006082P01, q11EdgeS005G006082P02, q11EdgeS005G006082P03, q11EdgeS005G006082P04, q11EdgeS005G006082P05, q11EdgeS005G006082P06, q11EdgeS005G006082P07, q11EdgeS005G006082P08]
def q11EdgeS005G006082FE : List EV := [q11EdgeS005G006082F00, q11EdgeS005G006082F01, q11EdgeS005G006082F02, q11EdgeS005G006082F03, q11EdgeS005G006082F04]
theorem q11EdgeS005G006082PE_exact : q11PEdges q11EdgeS005G006082X q11EdgeS005G006082Y = q11EdgeS005G006082PE := by
  change [edge (q11EdgeS005G006082X - pinnedEdge 0) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X - pinnedEdge 1) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X - pinnedEdge 2) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X - pinnedEdge 3) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X - pinnedEdge 4) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X - pinnedEdge 5) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X - pinnedEdge 6) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X - pinnedEdge 7) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X - pinnedEdge 8) q11EdgeS005G006082Y] = q11EdgeS005G006082PE
  rw [q11EdgeS005G006082P00_exact, q11EdgeS005G006082P01_exact, q11EdgeS005G006082P02_exact, q11EdgeS005G006082P03_exact, q11EdgeS005G006082P04_exact, q11EdgeS005G006082P05_exact, q11EdgeS005G006082P06_exact, q11EdgeS005G006082P07_exact, q11EdgeS005G006082P08_exact]
  rfl
theorem q11EdgeS005G006082FE_exact : q11FEdges q11EdgeS005G006082X q11EdgeS005G006082Y = q11EdgeS005G006082FE := by
  change [edge (q11EdgeS005G006082X + frequencyEdge 0) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X + frequencyEdge 1) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X + frequencyEdge 2) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X + frequencyEdge 3) q11EdgeS005G006082Y, edge (q11EdgeS005G006082X + frequencyEdge 4) q11EdgeS005G006082Y] = q11EdgeS005G006082FE
  rw [q11EdgeS005G006082F00_exact, q11EdgeS005G006082F01_exact, q11EdgeS005G006082F02_exact, q11EdgeS005G006082F03_exact, q11EdgeS005G006082F04_exact]
  rfl
def q11EdgeS005G006082W : QI := ⟨((-2309919528006620866952174040710821757828884706940019 : Rat) / 468827396953631123004456960000000000000000000000000), ((-6159785403413725964395190375539565504339509544517971 : Rat) / 1250206391876349661345218560000000000000000000000000)⟩
def q11EdgeS005G006082D : QI := ⟨((14952977766433847101966658695995029660485636939 : Rat) / 5120845381125528212870015221760000000000000000), ((14952977817053683314699208894013305073203353931 : Rat) / 5120845381125528212870015221760000000000000000)⟩
theorem q11EdgeS005G006082WCore_exact : q11WIcore q11EdgeS005G006082X q11EdgeS005G006082PE q11EdgeS005G006082FE q11EdgeS005G006082E0 q11EdgeS005G006082E2 q11LiteralS005G006082FS48 = q11EdgeS005G006082W := by
  exact q11WICore082_exact q11EdgeS005G006082X q11EdgeS005G006082PE q11EdgeS005G006082FE q11EdgeS005G006082E0 q11EdgeS005G006082E2 q11LiteralS005G006082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G006082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G006082X = (Li2Lean.P0.Q11Data.N3.frac (11383922524483295387521) (9314763485464078645000)) := by unfold q11EdgeS005G006082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G006082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (249759382121) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (249759382125) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G006082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (197745464219) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (197745464223) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G006082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (152916096255) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (152916096259) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G006082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (57432568443) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (57432568445) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G006082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10371447403) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (2592861851) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G006082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (56368656735) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (28184328403) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G006082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (33932244635) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (16966122449) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G006082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14300494155) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (14300494159) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G006082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-4068047787) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-508505973) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G006082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (358900798419) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (717801596843) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G006082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (215038915115) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (860155660463) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G006082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (767195141601) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (3068780566411) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G006082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1172297388573) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (4689189554527) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G006082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (816349651917) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (6530797215345) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G006082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (47015598241) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (188062393197) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G006082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-86017450305) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-86017450303) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G006082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-122610337585) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-122610337505) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G006082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((249759382121 : Int) * (137438953472) - (-508505973) * (1099511627776)) * (1099511627776) = (253827429905) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (249759382121) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-508505973) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (253827429905) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((249759382125 : Int) * (1099511627776) - (-4068047787) * (1099511627776)) * (137438953472) = (31728428739) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (249759382125) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-4068047787) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (31728428739) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (253827429905) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (31728428739) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((47015598241 : Int) * (549755813888) - (-86017450303) * (137438953472)) * (549755813888) = (274079843267) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (47015598241) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-86017450303) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (274079843267) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((188062393197 : Int) * (549755813888) - (-86017450305) * (549755813888)) * (274877906944) = (137039921751) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (188062393197) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-86017450305) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (137039921751) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082E0.g q11EdgeS005G006082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (274079843267) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (137039921751) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((253827429905 : Int) * (549755813888) + (274079843267) * (1099511627776)) * (1099511627776) = (801987116439) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (253827429905) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (274079843267) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (801987116439) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((31728428739 : Int) * (274877906944) + (137039921751) * (137438953472)) * (274877906944) = (200496779229) * (137438953472) * (274877906944) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (31728428739) (137438953472)) + (Li2Lean.P0.Q11Data.N3.frac (137039921751) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (200496779229) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082E0.g q11EdgeS005G006082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (801987116439) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (200496779229) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (4883618718266990864629760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((11383922524483295387521 : Int) * (1257187716482548928405104471)) * (4883618718266990864629760000000000000000000000000) = (14311727563169407823627006747377393053786434706391) * (9314763485464078645000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (11383922524483295387521) (9314763485464078645000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14311727563169407823627006747377393053786434706391) (4883618718266990864629760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (9314763485464078645000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (610452339783373858078720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((11383922524483295387521 : Int) * (157148464642155793327314923)) * (610452339783373858078720000000000000000000000000) = (1788965946327804063693470107110005503705691275883) * (9314763485464078645000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (11383922524483295387521) (9314763485464078645000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1788965946327804063693470107110005503705691275883) (610452339783373858078720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (9314763485464078645000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (9314763485464078645000) ≤ (11383922524483295387521) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (11383922524483295387521) (9314763485464078645000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14311727563169407823627006747377393053786434706391) (4883618718266990864629760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1788965946327804063693470107110005503705691275883) (610452339783373858078720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0109 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((358900798419 : Int) * (549755813888) - (188062393197) * (549755813888)) * (274877906944) = (85419202611) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (358900798419) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (188062393197) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (85419202611) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((717801596843 : Int) * (137438953472) - (47015598241) * (1099511627776)) * (1099511627776) = (341676810915) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (717801596843) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (47015598241) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (341676810915) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (85419202611) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (341676810915) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (4883618718266990864629760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (4883618718266990864629760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((14311727563169407823627006747377393053786434706391 : Int) * (274877906944) + (85419202611) * (4883618718266990864629760000000000000000000000000)) * (4883618718266990864629760000000000000000000000000) = (15829327945856787063929461394622800158278622206391) * (4883618718266990864629760000000000000000000000000) * (274877906944) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (14311727563169407823627006747377393053786434706391) (4883618718266990864629760000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (85419202611) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (15829327945856787063929461394622800158278622206391) (4883618718266990864629760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (610452339783373858078720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (305226169891686929039360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1788965946327804063693470107110005503705691275883 : Int) * (1099511627776) + (341676810915) * (610452339783373858078720000000000000000000000000)) * (305226169891686929039360000000000000000000000000) = (989332997212613580598695879778346362616395442629) * (610452339783373858078720000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1788965946327804063693470107110005503705691275883) (610452339783373858078720000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (341676810915) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (989332997212613580598695879778346362616395442629) (305226169891686929039360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15829327945856787063929461394622800158278622206391) (4883618718266990864629760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (989332997212613580598695879778346362616395442629) (305226169891686929039360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (4883618718266990864629760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (4883618718266990864629760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((15829327945856787063929461394622800158278622206391 : Int) * (2000000000000000000000) + (1693147180559945309417) * (4883618718266990864629760000000000000000000000000)) * (4883618718266990864629760000000000000000000000000) = (19963670577738551795833612913517511820451847166391) * (4883618718266990864629760000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (15829327945856787063929461394622800158278622206391) (4883618718266990864629760000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (19963670577738551795833612913517511820451847166391) (4883618718266990864629760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (305226169891686929039360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (305226169891686929039360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((989332997212613580598695879778346362616395442629 : Int) * (1000000000000000000000) + (846573590279972654709) * (305226169891686929039360000000000000000000000000)) * (305226169891686929039360000000000000000000000000) = (1247729411705223876342857962794211684966741682629) * (305226169891686929039360000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (989332997212613580598695879778346362616395442629) (305226169891686929039360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1247729411705223876342857962794211684966741682629) (305226169891686929039360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (19963670577738551795833612913517511820451847166391) (4883618718266990864629760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1247729411705223876342857962794211684966741682629) (305226169891686929039360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((249759382121 : Int) * (1099511627776) - (197745464223) * (1099511627776)) * (549755813888) = (26006958949) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (249759382121) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (197745464223) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26006958949) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((249759382125 : Int) * (1099511627776) - (197745464219) * (1099511627776)) * (549755813888) = (26006958953) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (249759382125) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (197745464219) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26006958953) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (26006958949) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (26006958953) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (26006958949)) * (51539607552000000000000) = (182048712643) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26006958949) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (26006958953)) * (51539607552000000000000) = (182048712671) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (26006958953) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0220 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((197745464219 : Int) * (1099511627776) - (152916096259) * (1099511627776)) * (137438953472) = (5603670995) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (197745464219) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (152916096259) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5603670995) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((197745464223 : Int) * (1099511627776) - (152916096255) * (1099511627776)) * (34359738368) = (1400917749) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (197745464223) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (152916096255) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1400917749) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5603670995) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (1400917749) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (5603670995)) * (1) = (0) * (1) * (137438953472) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (5603670995) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (1400917749)) * (1) = (0) * (1) * (34359738368) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1400917749) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((152916096255 : Int) * (549755813888) - (57432568445) * (1099511627776)) * (1099511627776) = (38050959365) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (152916096255) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (57432568445) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (38050959365) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((152916096259 : Int) * (549755813888) - (57432568443) * (1099511627776)) * (1099511627776) = (38050959373) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (152916096259) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (57432568443) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (38050959373) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (38050959365) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (38050959373) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (38050959365)) * (3298534883328000000000) = (32785515194601081869) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (38050959365) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (32785515194601081869) (3298534883328000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (38050959373)) * (16492674416640000000000) = (163927576007470259369) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (38050959373) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (163927576007470259369) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (32785515194601081869) (3298534883328000000000)), (Li2Lean.P0.Q11Data.N3.frac (163927576007470259369) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((57432568443 : Int) * (34359738368) - (2592861851) * (549755813888)) * (549755813888) = (15946778827) * (549755813888) * (34359738368) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (57432568443) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2592861851) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (15946778827) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((57432568445 : Int) * (137438953472) - (10371447403) * (549755813888)) * (549755813888) = (15946778833) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (57432568445) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (10371447403) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (15946778833) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15946778827) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (15946778833) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (15946778827)) * (206158430208000000000000) = (3300012608984761817483) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (15946778827) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (3300012608984761817483) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (15946778833)) * (206158430208000000000000) = (3300012610226396624657) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (15946778833) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (3300012610226396624657) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3300012608984761817483) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3300012610226396624657) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((10371447403 : Int) * (549755813888) - (28184328403) * (137438953472)) * (549755813888) = (13301461209) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (10371447403) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (28184328403) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (13301461209) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((2592861851 : Int) * (1099511627776) - (56368656735) * (34359738368)) * (1099511627776) = (26602922497) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (2592861851) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (56368656735) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (26602922497) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13301461209) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (26602922497) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (13301461209)) * (1374389534720000000000) = (23131612760652126311) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (13301461209) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (23131612760652126311) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (26602922497)) * (8246337208320000000000) = (138789676976062380989) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (26602922497) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (138789676976062380989) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23131612760652126311) (1374389534720000000000)), (Li2Lean.P0.Q11Data.N3.frac (138789676976062380989) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((56368656735 : Int) * (549755813888) - (16966122449) * (1099511627776)) * (1099511627776) = (22436411837) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (56368656735) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (16966122449) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (22436411837) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((28184328403 : Int) * (1099511627776) - (33932244635) * (549755813888)) * (1099511627776) = (22436412171) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (28184328403) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (33932244635) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (22436412171) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (22436411837) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (22436412171) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (22436411837)) * (103079215104000000000000) = (1804217361298950422447) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (22436411837) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1804217361298950422447) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (22436412171)) * (34359738368000000000000) = (601405796052486911267) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (22436412171) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (601405796052486911267) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1804217361298950422447) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (601405796052486911267) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((33932244635 : Int) * (1099511627776) - (14300494159) * (1099511627776)) * (274877906944) = (4907937619) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (33932244635) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (14300494159) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (4907937619) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((16966122449 : Int) * (1099511627776) - (14300494155) * (549755813888)) * (1099511627776) = (19631750743) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (16966122449) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (14300494155) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (19631750743) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4907937619) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (19631750743) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (4907937619)) * (25769803776000000000000) = (460119151776342062381) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (4907937619) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (460119151776342062381) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (19631750743)) * (103079215104000000000000) = (1840476632136618249257) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19631750743) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1840476632136618249257) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (460119151776342062381) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1840476632136618249257) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0531 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((14300494155 : Int) * (137438953472) - (-508505973) * (1099511627776)) * (1099511627776) = (18368541939) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (14300494155) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-508505973) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (18368541939) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((14300494159 : Int) * (1099511627776) - (-4068047787) * (1099511627776)) * (549755813888) = (9184270973) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (14300494159) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-4068047787) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9184270973) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18368541939) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (9184270973) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (18368541939)) * (34359738368000000000000) = (574016935587627152687) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18368541939) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (574016935587627152687) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (9184270973)) * (51539607552000000000000) = (861025403709565729027) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (9184270973) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (861025403709565729027) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (574016935587627152687) (34359738368000000000000)), (Li2Lean.P0.Q11Data.N3.frac (861025403709565729027) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0574 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0575 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((215038915115 : Int) * (1099511627776) - (717801596843) * (137438953472)) * (1099511627776) = (1002509724077) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (215038915115) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (717801596843) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1002509724077) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((860155660463 : Int) * (549755813888) - (358900798419) * (549755813888)) * (137438953472) = (125313715511) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (860155660463) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (358900798419) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (125313715511) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1002509724077) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (125313715511) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (1002509724077)) * (206158430208000000000000) = (146275332474697555524907) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1002509724077) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (146275332474697555524907) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (125313715511)) * (25769803776000000000000) = (18284416559537819509201) * (187500000000) * (137438953472) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (125313715511) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (18284416559537819509201) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146275332474697555524907) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (18284416559537819509201) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0618 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0619 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((767195141601 : Int) * (549755813888) - (860155660463) * (274877906944)) * (549755813888) = (674234622739) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (767195141601) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (860155660463) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (674234622739) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((3068780566411 : Int) * (137438953472) - (215038915115) * (1099511627776)) * (1099511627776) = (1348469245491) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (3068780566411) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (215038915115) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1348469245491) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (674234622739) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1348469245491) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (674234622739)) * (164926744166400000000000) = (43965401998090203524359) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (674234622739) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (43965401998090203524359) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (1348469245491)) * (109951162777600000000000) = (29310267999009369775757) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1348469245491) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (29310267999009369775757) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (43965401998090203524359) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (29310267999009369775757) (109951162777600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((1172297388573 : Int) * (1099511627776) - (3068780566411) * (274877906944)) * (1099511627776) = (1620408987881) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1172297388573) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (3068780566411) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1620408987881) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((4689189554527 : Int) * (274877906944) - (767195141601) * (1099511627776)) * (1099511627776) = (1620408988123) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (4689189554527) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (767195141601) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1620408988123) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F03.g q11EdgeS005G006082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1620408987881) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1620408988123) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1620408987881)) * (549755813888000000000000) = (3612181021207485679909) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1620408987881) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3612181021207485679909) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1620408988123)) * (549755813888000000000000) = (3612181021746946898447) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1620408988123) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3612181021746946898447) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F03.g q11EdgeS005G006082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3612181021207485679909) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3612181021746946898447) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0709 : ((816349651917 : Int) * (1099511627776) - (4689189554527) * (137438953472)) * (1099511627776) = (1841607660809) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (816349651917) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (4689189554527) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1841607660809) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((6530797215345 : Int) * (274877906944) - (1172297388573) * (1099511627776)) * (1099511627776) = (1841607661053) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (6530797215345) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1172297388573) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1841607661053) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F04.g q11EdgeS005G006082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1841607660809) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1841607661053) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1841607660809)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1841607660809) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1841607661053)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1841607661053) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F04.g q11EdgeS005G006082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (305226169891686929039360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (610452339783373858078720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((801987116439 : Int) * (305226169891686929039360000000000000000000000000) - (1247729411705223876342857962794211684966741682629) * (1099511627776)) * (610452339783373858078720000000000000000000000000) = (-2050193035092610900360546580140704272796032193383) * (1099511627776) * (305226169891686929039360000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (801987116439) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1247729411705223876342857962794211684966741682629) (305226169891686929039360000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2050193035092610900360546580140704272796032193383) (610452339783373858078720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (4883618718266990864629760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (4883618718266990864629760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((200496779229 : Int) * (4883618718266990864629760000000000000000000000000) - (19963670577738551795833612913517511820451847166391) * (274877906944)) * (4883618718266990864629760000000000000000000000000) = (-16401544269077201685404882016176737284319034666391) * (274877906944) * (4883618718266990864629760000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (200496779229) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (19963670577738551795833612913517511820451847166391) (4883618718266990864629760000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16401544269077201685404882016176737284319034666391) (4883618718266990864629760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082E0.g q11EdgeS005G006082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2050193035092610900360546580140704272796032193383) (610452339783373858078720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16401544269077201685404882016176737284319034666391) (4883618718266990864629760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (51539607552000000000000) + (182048712643) * (1)) * (51539607552000000000000) = (182048712643) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (51539607552000000000000) + (182048712671) * (1)) * (51539607552000000000000) = (182048712671) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((182048712643 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (182048712643) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((182048712671 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (182048712671) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (3298534883328000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((182048712643 : Int) * (3298534883328000000000) + (32785515194601081869) * (51539607552000000000000)) * (137438953472000000000000) = (1366063133593841644923) * (51539607552000000000000) * (3298534883328000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (182048712643) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (32785515194601081869) (3298534883328000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1366063133593841644923) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((182048712671 : Int) * (16492674416640000000000) + (163927576007470259369) * (51539607552000000000000)) * (137438953472000000000000) = (1366063133881048728531) * (51539607552000000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (182048712671) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (163927576007470259369) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1366063133881048728531) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1366063133593841644923) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1366063133881048728531) (137438953472000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((1366063133593841644923 : Int) * (206158430208000000000000) + (3300012608984761817483) * (137438953472000000000000)) * (82463372083200000000000) = (2139642923750209713947) * (137438953472000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (1366063133593841644923) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3300012608984761817483) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2139642923750209713947) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((1366063133881048728531 : Int) * (206158430208000000000000) + (3300012610226396624657) * (137438953472000000000000)) * (412316860416000000000000) = (10698214622095939434907) * (137438953472000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (1366063133881048728531) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3300012610226396624657) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10698214622095939434907) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2139642923750209713947) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (10698214622095939434907) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((2139642923750209713947 : Int) * (1374389534720000000000) + (23131612760652126311) * (82463372083200000000000)) * (82463372083200000000000) = (3527539689389337292607) * (82463372083200000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (2139642923750209713947) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (23131612760652126311) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3527539689389337292607) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((10698214622095939434907 : Int) * (8246337208320000000000) + (138789676976062380989) * (412316860416000000000000)) * (412316860416000000000000) = (17637698470899058484357) * (412316860416000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (10698214622095939434907) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (138789676976062380989) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17637698470899058484357) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3527539689389337292607) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (17637698470899058484357) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((3527539689389337292607 : Int) * (103079215104000000000000) + (1804217361298950422447) * (82463372083200000000000)) * (137438953472000000000000) = (8284855964047496050941) * (82463372083200000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (3527539689389337292607) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1804217361298950422447) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8284855964047496050941) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((17637698470899058484357 : Int) * (34359738368000000000000) + (601405796052486911267) * (412316860416000000000000)) * (412316860416000000000000) = (24854568023528901419561) * (412316860416000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (17637698470899058484357) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (601405796052486911267) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24854568023528901419561) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8284855964047496050941) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (24854568023528901419561) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((8284855964047496050941 : Int) * (25769803776000000000000) + (460119151776342062381) * (137438953472000000000000)) * (412316860416000000000000) = (32216474320563961150919) * (137438953472000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (8284855964047496050941) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (460119151776342062381) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (32216474320563961150919) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((24854568023528901419561 : Int) * (103079215104000000000000) + (1840476632136618249257) * (412316860416000000000000)) * (412316860416000000000000) = (32216474552075374416589) * (412316860416000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (24854568023528901419561) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1840476632136618249257) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (32216474552075374416589) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (32216474320563961150919) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (32216474552075374416589) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((32216474320563961150919 : Int) * (34359738368000000000000) + (574016935587627152687) * (412316860416000000000000)) * (412316860416000000000000) = (39104677547615486983163) * (412316860416000000000000) * (34359738368000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (32216474320563961150919) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (574016935587627152687) (34359738368000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (39104677547615486983163) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((32216474552075374416589 : Int) * (51539607552000000000000) + (861025403709565729027) * (412316860416000000000000)) * (27487790694400000000000) = (2606978518783460016587) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (32216474552075374416589) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (861025403709565729027) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2606978518783460016587) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39104677547615486983163) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2606978518783460016587) (27487790694400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (39104677547615486983163)) * (206158430208000000000000) = (39104677547615486983163) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (39104677547615486983163) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (39104677547615486983163) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (2606978518783460016587)) * (13743895347200000000000) = (2606978518783460016587) * (1) * (27487790694400000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (2606978518783460016587) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2606978518783460016587) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (39104677547615486983163) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2606978518783460016587) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (610452339783373858078720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (156275798984543707668152320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-2050193035092610900360546580140704272796032193383 : Int) * (13743895347200000000000) - (2606978518783460016587) * (610452339783373858078720000000000000000000000000)) * (156275798984543707668152320000000000000000000000000) = (-554492224984383931316278461013340084466417786427923) * (610452339783373858078720000000000000000000000000) * (13743895347200000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-2050193035092610900360546580140704272796032193383) (610452339783373858078720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (2606978518783460016587) (13743895347200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-554492224984383931316278461013340084466417786427923) (156275798984543707668152320000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (4883618718266990864629760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (468827396953631123004456960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-16401544269077201685404882016176737284319034666391 : Int) * (206158430208000000000000) - (39104677547615486983163) * (4883618718266990864629760000000000000000000000000)) * (468827396953631123004456960000000000000000000000000) = (-1663476673300985515300020734193400476280500130707911) * (4883618718266990864629760000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-16401544269077201685404882016176737284319034666391) (4883618718266990864629760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (39104677547615486983163) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1663476673300985515300020734193400476280500130707911) (468827396953631123004456960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082E0.g q11EdgeS005G006082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-554492224984383931316278461013340084466417786427923) (156275798984543707668152320000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1663476673300985515300020734193400476280500130707911) (468827396953631123004456960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (206158430208000000000000) + (146275332474697555524907) * (1)) * (206158430208000000000000) = (146275332474697555524907) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (146275332474697555524907) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (146275332474697555524907) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (25769803776000000000000) + (18284416559537819509201) * (1)) * (25769803776000000000000) = (18284416559537819509201) * (1) * (25769803776000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (18284416559537819509201) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18284416559537819509201) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (146275332474697555524907) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (18284416559537819509201) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((146275332474697555524907 : Int) * (164926744166400000000000) + (43965401998090203524359) * (206158430208000000000000)) * (274877906944000000000000) = (268309446629747079907141) * (206158430208000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (146275332474697555524907) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (43965401998090203524359) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (268309446629747079907141) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((18284416559537819509201 : Int) * (109951162777600000000000) + (29310267999009369775757) * (25769803776000000000000)) * (1649267441664000000000000) = (1609856679795560995225219) * (25769803776000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (18284416559537819509201) (25769803776000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (29310267999009369775757) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1609856679795560995225219) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (268309446629747079907141) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1609856679795560995225219) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((268309446629747079907141 : Int) * (549755813888000000000000) + (3612181021207485679909) * (274877906944000000000000)) * (549755813888000000000000) = (540231074280701645494191) * (274877906944000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (268309446629747079907141) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3612181021207485679909) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (540231074280701645494191) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((1609856679795560995225219 : Int) * (549755813888000000000000) + (3612181021746946898447) * (1649267441664000000000000)) * (20615843020800000000000) = (20258665285760022949007) * (1649267441664000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (1609856679795560995225219) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3612181021746946898447) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20258665285760022949007) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F03.g q11EdgeS005G006082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (540231074280701645494191) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20258665285760022949007) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((540231074280701645494191 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (540231074280701645494191) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (540231074280701645494191) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (540231074280701645494191) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((20258665285760022949007 : Int) * (1) + (0) * (20615843020800000000000)) * (20615843020800000000000) = (20258665285760022949007) * (20615843020800000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (20258665285760022949007) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (20258665285760022949007) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F03.g q11EdgeS005G006082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F04.g q11EdgeS005G006082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (540231074280701645494191) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20258665285760022949007) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (156275798984543707668152320000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (468827396953631123004456960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-554492224984383931316278461013340084466417786427923 : Int) * (20615843020800000000000) - (20258665285760022949007) * (156275798984543707668152320000000000000000000000000)) * (468827396953631123004456960000000000000000000000000) = (-2124181449533318215270848248896316817499631777252519) * (156275798984543707668152320000000000000000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-554492224984383931316278461013340084466417786427923) (156275798984543707668152320000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20258665285760022949007) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2124181449533318215270848248896316817499631777252519) (468827396953631123004456960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (468827396953631123004456960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (3750619175629048984035655680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-1663476673300985515300020734193400476280500130707911 : Int) * (549755813888000000000000) - (540231074280701645494191) * (468827396953631123004456960000000000000000000000000)) * (3750619175629048984035655680000000000000000000000000) = (-16993451583006696646253525841105199060232669258553913) * (468827396953631123004456960000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-1663476673300985515300020734193400476280500130707911) (468827396953631123004456960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (540231074280701645494191) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16993451583006696646253525841105199060232669258553913) (3750619175629048984035655680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082E0.g q11EdgeS005G006082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F03.g q11EdgeS005G006082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F04.g q11EdgeS005G006082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2124181449533318215270848248896316817499631777252519) (468827396953631123004456960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16993451583006696646253525841105199060232669258553913) (3750619175629048984035655680000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-122610337505) * (51539607552000000000000)) * (51539607552000000000000) = (10209373140972333314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-122610337505) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10209373140972333314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-122610337585) * (103079215104000000000000)) * (103079215104000000000000) = (20418746289529219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-122610337585) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20418746289529219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G006082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10209373140972333314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20418746289529219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (10209373140972333314171)) * (25769803776000000000000) = (10209373140972333314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (10209373140972333314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10209373140972333314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (20418746289529219454039)) * (51539607552000000000000) = (20418746289529219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (20418746289529219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20418746289529219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G006082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10209373140972333314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (20418746289529219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (468827396953631123004456960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (468827396953631123004456960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-2124181449533318215270848248896316817499631777252519 : Int) * (51539607552000000000000) - (20418746289529219454039) * (468827396953631123004456960000000000000000000000000)) * (468827396953631123004456960000000000000000000000000) = (-2309919528006620866952174040710821757828884706940019) * (468827396953631123004456960000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-2124181449533318215270848248896316817499631777252519) (468827396953631123004456960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (20418746289529219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2309919528006620866952174040710821757828884706940019) (468827396953631123004456960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (3750619175629048984035655680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (1250206391876349661345218560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-16993451583006696646253525841105199060232669258553913 : Int) * (25769803776000000000000) - (10209373140972333314171) * (3750619175629048984035655680000000000000000000000000)) * (1250206391876349661345218560000000000000000000000000) = (-6159785403413725964395190375539565504339509544517971) * (3750619175629048984035655680000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-16993451583006696646253525841105199060232669258553913) (3750619175629048984035655680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (10209373140972333314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-6159785403413725964395190375539565504339509544517971) (1250206391876349661345218560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082E0.g q11EdgeS005G006082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F03.g q11EdgeS005G006082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F04.g q11EdgeS005G006082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G006082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2309919528006620866952174040710821757828884706940019) (468827396953631123004456960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6159785403413725964395190375539565504339509544517971) (1250206391876349661345218560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G006082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2309919528006620866952174040710821757828884706940019) (468827396953631123004456960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-6159785403413725964395190375539565504339509544517971) (1250206391876349661345218560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G006082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082E0.g q11EdgeS005G006082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F03.g q11EdgeS005G006082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F04.g q11EdgeS005G006082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G006082FS48.v))) q11EdgeS005G006082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082E0.g q11EdgeS005G006082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G006082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F00.g q11EdgeS005G006082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P00.g q11EdgeS005G006082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P01.g q11EdgeS005G006082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P02.g q11EdgeS005G006082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P03.g q11EdgeS005G006082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P04.g q11EdgeS005G006082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P05.g q11EdgeS005G006082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P06.g q11EdgeS005G006082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082P07.g q11EdgeS005G006082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F01.g q11EdgeS005G006082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F02.g q11EdgeS005G006082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F03.g q11EdgeS005G006082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G006082F04.g q11EdgeS005G006082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G006082FS48.v))) = q11EdgeS005G006082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G006082DCore_exact : q11DIcore q11EdgeS005G006082Xp q11EdgeS005G006082Yp q11EdgeS005G006082PE q11EdgeS005G006082FE q11EdgeS005G006082E0 q11EdgeS005G006082E2 q11LiteralS005G006082FS48 = q11EdgeS005G006082D := by
  refine q11DICore082_exact q11EdgeS005G006082Xp q11EdgeS005G006082Yp q11EdgeS005G006082PE q11EdgeS005G006082FE q11EdgeS005G006082E0 q11EdgeS005G006082E2 q11LiteralS005G006082FS48 q11EdgeGlobals082L11 q11EdgeS005G006082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G006082Xp = N3.frac (-2374959892471800000) (1862952697092815729) := by simp only [q11EdgeS005G006082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G006082Yp = N3.frac (31383832365745198059) (372590539418563145800) := by simp only [q11EdgeS005G006082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G006082FS48.c0 = N3.frac (-8615948064719569345781896264767703848715425868719574605832974728618416061118552572214955271808159958404868581032687576828658555493124262087398206550306525548006382350546851223735634205148249422036695118163746639421124689880423259993916804180340495232072128373841158122545595673510346410014795569422981298139539757906353972666904962902592827525160237009291369530561817993596475226418441232887382443554841253277800470484679339699333431052021925001725248016999461732670027387221750664349396020953210068210017967093106186650053537020733464054517851757821568381530200238208775104219293905804730027669141883022328394571150229632972677197343094738815256210339991100232711734772391408483559941096626086994335349434897277023919241842121112562343704214883864955874097388732971746153079995431716139836236894146009041924080481802096511270840204794334626481108239256319620952000319174275839) (9325835057101723817428776877549334375419280109673951737232706983831509026032900674445762722713070226305842173861928557510220889020598473565638565052885076360178046829113143000599961258801800458490374256888119723126278875304017066097964170528881319153637665231127239833736550471416337673066665135374754129233016734484823171981372692369512046528225846218146912984476571097520933857146165264425017436340461009508576693697361811426816660259790849169167891204341092949669624307816594189302727316935425068215492152448980966139096911669053679787460865654188100113245480568981284351953508119590902740662379094428208057101479895889384614816782089306333868522918956113289654579098483506492793744469626525968789431898574109094135005317145846777731777430813456686179143018677271827253732128124071880944482824241361152005502023132763823491836414426785021891510411477597051047999680825724161) := by simp only [q11LiteralS005G006082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G006082FS48.c1 = N3.frac (-7811363010809937514166717447700720093022606690640187286773150815095547752655067514034540673711849787708830579581007859524384735746066703172346264091935228275121854513513286365889388645191868192160756652337494902469179688442678714185672637363382339731256816286854692027879467881027731231867806815377991747437805884808704287188978234181537766925067057946657907644309505440270167810251539745244500638563216461050152669323079000706563469669073436119574053924596857213262142359259176285785021706619063025813175325713004168632722420191271585105729054412893314772906499502774737441046798657528020374561042218254114679078974949690651958567614486446448121589940030858928359507677716447543823970122646924310946723344012825027840713875545904955300507620393987222689357693761503914028251892609794295645314677696834730514464838283348281092346723834289759982133814635485946587033494183271195080619126956128369) (17373589572270389568386728612713086056710243589634844343560094574941715274975548245613176298583652473316507495535194430160925254677891191648664514632764173402142087656079219857354645236262261994207926046476411791592898605862989021089872058314471099813705480994838162698710366545127784403852049118378114500905226559655156892891201393155477268516716824810003242880034146017192632372965796871280107575874573407078996576948457565960323857259850601586979349218095179364038318370004028815602161992517720543283035606218459878993827572417558919456036430482030135755941203864180640060961017864486128227608919520044124531378045943721955765359047690520133370600325757928022475659903905554947981026774024455775884914346077089360453045033783865739853942275335135926116815157131186307058249971782006476669944318768884118939617760109809236326190943801410987925761531398910679081500819310692317080619126956128369) := by simp only [q11LiteralS005G006082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G006082FS48.s0 = N3.frac (3568842733761550890805863728931228183441322842148440832713687804392933736784498645867104188149282073267121101236897523591692003537221672227350038213638358751495706566561547172420795061152346426730212893539523219130452949543430054465331592184145826039135547101846072771253445019244278663950365350704157631253922697650514395598258421000805725026107870697607127608561622530853837625127648594345126230165370855897185467460010348971603140503771311785066958011036716397627598301377077233257137152180398791600513771985191624856443349887774180941772358274913290330087667934080273949981357992826136122121284398598002687323611389067879323152913754080706924127192746580417331696942648698595226689282011232202731913676273852525681604002989972958485066419258786949553347717549654841381222531633341345004686237013222295954861696764224808221217681523529503426964348810725100886868128000000000) (9325835057101723817428776877549334375419280109673951737232706983831509026032900674445762722713070226305842173861928557510220889020598473565638565052885076360178046829113143000599961258801800458490374256888119723126278875304017066097964170528881319153637665231127239833736550471416337673066665135374754129233016734484823171981372692369512046528225846218146912984476571097520933857146165264425017436340461009508576693697361811426816660259790849169167891204341092949669624307816594189302727316935425068215492152448980966139096911669053679787460865654188100113245480568981284351953508119590902740662379094428208057101479895889384614816782089306333868522918956113289654579098483506492793744469626525968789431898574109094135005317145846777731777430813456686179143018677271827253732128124071880944482824241361152005502023132763823491836414426785021891510411477597051047999680825724161) := by simp only [q11LiteralS005G006082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G006082FS48.s1 = N3.frac (-15518512252759693135856409445036040266048813248433157913732958575518807807597109231884296206970959192694081038138644523709684907854905936884646894789598564282454186417505054515162538466121186902899009081512571334222749794204252089594598836355344474193687723038898502433875196233035801031487568477704888545470679954370116235457254233845921491516911148471586644065050433836481808554229646493228916524175352235563973979053875301983265339349673343936777816106650446837801398601315697544094411314528328625683687935299340521076915652186955313110533857476113395068262938880788915649596174174215180003667749484747024141097726528820199206469270717048289582967518028924922752456877154597937115677962188866236277120799456647766035745283532815728024624614090573681943597882879767108658731761644238741443261522160118215656037888400741504086377118129272078211015073307588147264496169785820145073585006000000000) (17373589572270389568386728612713086056710243589634844343560094574941715274975548245613176298583652473316507495535194430160925254677891191648664514632764173402142087656079219857354645236262261994207926046476411791592898605862989021089872058314471099813705480994838162698710366545127784403852049118378114500905226559655156892891201393155477268516716824810003242880034146017192632372965796871280107575874573407078996576948457565960323857259850601586979349218095179364038318370004028815602161992517720543283035606218459878993827572417558919456036430482030135755941203864180640060961017864486128227608919520044124531378045943721955765359047690520133370600325757928022475659903905554947981026774024455775884914346077089360453045033783865739853942275335135926116815157131186307058249971782006476669944318768884118939617760109809236326190943801410987925761531398910679081500819310692317080619126956128369) := by simp only [q11LiteralS005G006082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G006082FS48.v.lo = N3.frac (-122610337585) (1099511627776) := by simp only [q11LiteralS005G006082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G006082FS48.v.hi = N3.frac (-122610337505) (1099511627776) := by simp only [q11LiteralS005G006082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G006082FS48.d.lo = N3.frac (320560921321) (1099511627776) := by simp only [q11LiteralS005G006082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G006082FS48.d.hi = N3.frac (80140230543) (274877906944) := by simp only [q11LiteralS005G006082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G006082P00.g.lo = N3.frac (249759382121) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G006082P00.g.hi = N3.frac (249759382125) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G006082P00.l.lo = N3.frac (111391174921) (274877906944) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G006082P00.l.hi = N3.frac (445564699685) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G006082P00.a.lo = N3.frac (775451133883) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G006082P00.a.hi = N3.frac (775451133885) (1099511627776) := by simp only [q11EdgeS005G006082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G006082PE.getD 0 dflt).g.lo = q11EdgeS005G006082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G006082PE.getD 0 dflt).g.lo = N3.frac (249759382121) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G006082PE.getD 0 dflt).g.hi = q11EdgeS005G006082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G006082PE.getD 0 dflt).g.hi = N3.frac (249759382125) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G006082PE.getD 0 dflt).l.lo = q11EdgeS005G006082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G006082PE.getD 0 dflt).l.lo = N3.frac (111391174921) (274877906944) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G006082PE.getD 0 dflt).l.hi = q11EdgeS005G006082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G006082PE.getD 0 dflt).l.hi = N3.frac (445564699685) (1099511627776) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G006082PE.getD 0 dflt).a.lo = q11EdgeS005G006082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G006082PE.getD 0 dflt).a.lo = N3.frac (775451133883) (1099511627776) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G006082PE.getD 0 dflt).a.hi = q11EdgeS005G006082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G006082PE.getD 0 dflt).a.hi = N3.frac (775451133885) (1099511627776) := hBridge33.trans hBridge22
  have hInt35 : 0 < (1862952697092815729 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-2374959892471800000 : Int) * 1 < (0 : Int) * 1862952697092815729 := by decide +kernel
  have hBridge38 : q11EdgeS005G006082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-2374959892471800000 : Int) * (445564699685 : Int) * (32005283632034551330437595136 : Int) = (-16534348300829960302052859375 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) = N3.frac (-16534348300829960302052859375) (32005283632034551330437595136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-2374959892471800000 : Int) * (111391174921 : Int) * (8001320908008637832609398784 : Int) = (-4133587075198212888433246875 : Int) * 1862952697092815729 * 274877906944 := by decide +kernel
  have hBridge48 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) = N3.frac (-4133587075198212888433246875) (8001320908008637832609398784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := by decide +kernel
  have hInt50 : 0 < (372590539418563145800 : Int) := by decide +kernel
  have hInt51 : (0 : Int) * 372590539418563145800 ≤ (31383832365745198059 : Int) * 1 := by decide +kernel
  have hBridge52 : (0 : Rat) ≤ q11EdgeS005G006082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (31383832365745198059 : Int) * (775451133883 : Int) * (409667630490042257029601217740800 : Int) = (24336628393611108203113960733097 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge57 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo) = N3.frac (24336628393611108203113960733097) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (31383832365745198059 : Int) * (775451133885 : Int) * (81933526098008451405920243548160 : Int) = (4867325678734775173569090225843 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge62 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi) = N3.frac (4867325678734775173569090225843) (81933526098008451405920243548160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-16534348300829960302052859375 : Int) * 409667630490042257029601217740800 + (24336628393611108203113960733097 : Int) * 32005283632034551330437595136) * (409667630490042257029601217740800 : Int) = (-187303029857012383663162639266903 : Int) * 32005283632034551330437595136 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) = N3.frac (-187303029857012383663162639266903) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (8001320908008637832609398784 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-4133587075198212888433246875 : Int) * 81933526098008451405920243548160 + (4867325678734775173569090225843 : Int) * 8001320908008637832609398784) * (81933526098008451405920243548160 : Int) = (-37460605971294924803987357774157 : Int) * 8001320908008637832609398784 * 81933526098008451405920243548160 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) = N3.frac (-37460605971294924803987357774157) (81933526098008451405920243548160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G006082P01.g.lo = N3.frac (197745464219) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G006082P01.g.hi = N3.frac (197745464223) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G006082P01.l.lo = N3.frac (193479824405) (549755813888) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G006082P01.l.hi = N3.frac (386959648811) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G006082P01.a.lo = N3.frac (701792388289) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G006082P01.a.hi = N3.frac (701792388291) (1099511627776) := by simp only [q11EdgeS005G006082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G006082PE.getD 1 dflt).g.lo = q11EdgeS005G006082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G006082PE.getD 1 dflt).g.lo = N3.frac (197745464219) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G006082PE.getD 1 dflt).g.hi = q11EdgeS005G006082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G006082PE.getD 1 dflt).g.hi = N3.frac (197745464223) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G006082PE.getD 1 dflt).l.lo = q11EdgeS005G006082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G006082PE.getD 1 dflt).l.lo = N3.frac (193479824405) (549755813888) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G006082PE.getD 1 dflt).l.hi = q11EdgeS005G006082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G006082PE.getD 1 dflt).l.hi = N3.frac (386959648811) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G006082PE.getD 1 dflt).a.lo = q11EdgeS005G006082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G006082PE.getD 1 dflt).a.lo = N3.frac (701792388289) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G006082PE.getD 1 dflt).a.hi = q11EdgeS005G006082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G006082PE.getD 1 dflt).a.hi = N3.frac (701792388291) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-2374959892471800000 : Int) * (386959648811 : Int) * (32005283632034551330437595136 : Int) = (-14359588217673407042516090625 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) = N3.frac (-14359588217673407042516090625) (32005283632034551330437595136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2374959892471800000 : Int) * (193479824405 : Int) * (16002641816017275665218797568 : Int) = (-7179794108818149147098109375 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge100 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) = N3.frac (-7179794108818149147098109375) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (31383832365745198059 : Int) * (701792388289 : Int) * (409667630490042257029601217740800 : Int) = (22024934669617939499058937131051 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo) = N3.frac (22024934669617939499058937131051) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (31383832365745198059 : Int) * (701792388291 : Int) * (409667630490042257029601217740800 : Int) = (22024934669680707163790427527169 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi) = N3.frac (22024934669680707163790427527169) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-14359588217673407042516090625 : Int) * 409667630490042257029601217740800 + (22024934669617939499058937131051 : Int) * 32005283632034551330437595136) * (409667630490042257029601217740800 : Int) = (-161777794516601670645147022868949 : Int) * 32005283632034551330437595136 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) = N3.frac (-161777794516601670645147022868949) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-7179794108818149147098109375 : Int) * 409667630490042257029601217740800 + (22024934669680707163790427527169 : Int) * 16002641816017275665218797568) * (409667630490042257029601217740800 : Int) = (-161777794516063911001921172472831 : Int) * 16002641816017275665218797568 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) = N3.frac (-161777794516063911001921172472831) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G006082P02.g.lo = N3.frac (152916096255) (1099511627776) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G006082P02.g.hi = N3.frac (152916096259) (1099511627776) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G006082P02.l.lo = N3.frac (661692835729) (2199023255552) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G006082P02.l.hi = N3.frac (661692835731) (2199023255552) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G006082P02.a.lo = N3.frac (310009474253) (549755813888) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G006082P02.a.hi = N3.frac (155004737127) (274877906944) := by simp only [q11EdgeS005G006082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G006082PE.getD 2 dflt).g.lo = q11EdgeS005G006082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G006082PE.getD 2 dflt).g.lo = N3.frac (152916096255) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G006082PE.getD 2 dflt).g.hi = q11EdgeS005G006082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G006082PE.getD 2 dflt).g.hi = N3.frac (152916096259) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G006082PE.getD 2 dflt).l.lo = q11EdgeS005G006082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G006082PE.getD 2 dflt).l.lo = N3.frac (661692835729) (2199023255552) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G006082PE.getD 2 dflt).l.hi = q11EdgeS005G006082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G006082PE.getD 2 dflt).l.hi = N3.frac (661692835731) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G006082PE.getD 2 dflt).a.lo = q11EdgeS005G006082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G006082PE.getD 2 dflt).a.lo = N3.frac (310009474253) (549755813888) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G006082PE.getD 2 dflt).a.hi = q11EdgeS005G006082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G006082PE.getD 2 dflt).a.hi = N3.frac (155004737127) (274877906944) := hBridge137.trans hBridge126
  have hInt139 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-2374959892471800000 : Int) * (661692835731 : Int) * (64010567264069102660875190272 : Int) = (-24554592906204002827341965625 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) = N3.frac (-24554592906204002827341965625) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-2374959892471800000 : Int) * (661692835729 : Int) * (64010567264069102660875190272 : Int) = (-24554592906129785330702221875 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge148 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) = N3.frac (-24554592906129785330702221875) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (31383832365745198059 : Int) * (310009474253 : Int) * (204833815245021128514800608870400 : Int) = (9729285371748954056829946074927 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge153 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo) = N3.frac (9729285371748954056829946074927) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (31383832365745198059 : Int) * (155004737127 : Int) * (102416907622510564257400304435200 : Int) = (4864642685890168944597845636493 : Int) * 372590539418563145800 * 274877906944 := by decide +kernel
  have hBridge158 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi) = N3.frac (4864642685890168944597845636493) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-24554592906204002827341965625 : Int) * 204833815245021128514800608870400 + (9729285371748954056829946074927 : Int) * 64010567264069102660875190272) * (204833815245021128514800608870400 : Int) = (-68845411928103854990664343925073 : Int) * 64010567264069102660875190272 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) = N3.frac (-68845411928103854990664343925073) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-24554592906129785330702221875 : Int) * 102416907622510564257400304435200 + (4864642685890168944597845636493 : Int) * 64010567264069102660875190272) * (102416907622510564257400304435200 : Int) = (-34422705963917487584525709363507 : Int) * 64010567264069102660875190272 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) = N3.frac (-34422705963917487584525709363507) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G006082P03.g.lo = N3.frac (57432568443) (549755813888) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G006082P03.g.hi = N3.frac (57432568445) (549755813888) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G006082P03.l.lo = N3.frac (34849074965) (137438953472) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G006082P03.l.hi = N3.frac (278792599721) (1099511627776) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G006082P03.a.lo = N3.frac (529773709399) (1099511627776) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G006082P03.a.hi = N3.frac (529773709401) (1099511627776) := by simp only [q11EdgeS005G006082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G006082PE.getD 3 dflt).g.lo = q11EdgeS005G006082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G006082PE.getD 3 dflt).g.lo = N3.frac (57432568443) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G006082PE.getD 3 dflt).g.hi = q11EdgeS005G006082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G006082PE.getD 3 dflt).g.hi = N3.frac (57432568445) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G006082PE.getD 3 dflt).l.lo = q11EdgeS005G006082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G006082PE.getD 3 dflt).l.lo = N3.frac (34849074965) (137438953472) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G006082PE.getD 3 dflt).l.hi = q11EdgeS005G006082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G006082PE.getD 3 dflt).l.hi = N3.frac (278792599721) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G006082PE.getD 3 dflt).a.lo = q11EdgeS005G006082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G006082PE.getD 3 dflt).a.lo = N3.frac (529773709399) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G006082PE.getD 3 dflt).a.hi = q11EdgeS005G006082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G006082PE.getD 3 dflt).a.hi = N3.frac (529773709401) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-2374959892471800000 : Int) * (278792599721 : Int) * (32005283632034551330437595136 : Int) = (-10345644416489370916880746875 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) = N3.frac (-10345644416489370916880746875) (32005283632034551330437595136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-2374959892471800000 : Int) * (34849074965 : Int) * (4000660454004318916304699392 : Int) = (-1293205552056532771070109375 : Int) * 1862952697092815729 * 137438953472 := by decide +kernel
  have hBridge196 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) = N3.frac (-1293205552056532771070109375) (4000660454004318916304699392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (31383832365745198059 : Int) * (529773709399 : Int) * (409667630490042257029601217740800 : Int) = (16626329287557227238588364856541 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo) = N3.frac (16626329287557227238588364856541) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (31383832365745198059 : Int) * (529773709401 : Int) * (409667630490042257029601217740800 : Int) = (16626329287619994903319855252659 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi) = N3.frac (16626329287619994903319855252659) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-10345644416489370916880746875 : Int) * 409667630490042257029601217740800 + (16626329287557227238588364856541 : Int) * 32005283632034551330437595136) * (409667630490042257029601217740800 : Int) = (-115797919243506720497485195143459 : Int) * 32005283632034551330437595136 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) = N3.frac (-115797919243506720497485195143459) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (4000660454004318916304699392 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-1293205552056532771070109375 : Int) * 409667630490042257029601217740800 + (16626329287619994903319855252659 : Int) * 4000660454004318916304699392) * (409667630490042257029601217740800 : Int) = (-115797919242968960854259344747341 : Int) * 4000660454004318916304699392 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) = N3.frac (-115797919242968960854259344747341) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G006082P04.g.lo = N3.frac (10371447403) (137438953472) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G006082P04.g.hi = N3.frac (2592861851) (34359738368) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G006082P04.l.lo = N3.frac (465316439017) (2199023255552) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G006082P04.l.hi = N3.frac (454410585) (2147483648) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G006082P04.a.lo = N3.frac (215538443721) (549755813888) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G006082P04.a.hi = N3.frac (107769221861) (274877906944) := by simp only [q11EdgeS005G006082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G006082PE.getD 4 dflt).g.lo = q11EdgeS005G006082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G006082PE.getD 4 dflt).g.lo = N3.frac (10371447403) (137438953472) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G006082PE.getD 4 dflt).g.hi = q11EdgeS005G006082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G006082PE.getD 4 dflt).g.hi = N3.frac (2592861851) (34359738368) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G006082PE.getD 4 dflt).l.lo = q11EdgeS005G006082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G006082PE.getD 4 dflt).l.lo = N3.frac (465316439017) (2199023255552) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G006082PE.getD 4 dflt).l.hi = q11EdgeS005G006082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G006082PE.getD 4 dflt).l.hi = N3.frac (454410585) (2147483648) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G006082PE.getD 4 dflt).a.lo = q11EdgeS005G006082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G006082PE.getD 4 dflt).a.lo = N3.frac (215538443721) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G006082PE.getD 4 dflt).a.hi = q11EdgeS005G006082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G006082PE.getD 4 dflt).a.hi = N3.frac (107769221861) (274877906944) := hBridge233.trans hBridge222
  have hInt235 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2147483648 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (62510319593817483067260928 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-2374959892471800000 : Int) * (454410585 : Int) * (62510319593817483067260928 : Int) = (-16862608032650745843796875 : Int) * 1862952697092815729 * 2147483648 := by decide +kernel
  have hBridge239 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) = N3.frac (-16862608032650745843796875) (62510319593817483067260928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-2374959892471800000 : Int) * (465316439017 : Int) * (64010567264069102660875190272 : Int) = (-17267310624580862532690946875 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge244 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) = N3.frac (-17267310624580862532690946875) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (31383832365745198059 : Int) * (215538443721 : Int) * (204833815245021128514800608870400 : Int) = (6764422386113469660065769937539 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge249 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo) = N3.frac (6764422386113469660065769937539) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (31383832365745198059 : Int) * (107769221861 : Int) * (102416907622510564257400304435200 : Int) = (3382211193072426746215757567799 : Int) * 372590539418563145800 * 274877906944 := by decide +kernel
  have hBridge254 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi) = N3.frac (3382211193072426746215757567799) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (62510319593817483067260928 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-16862608032650745843796875 : Int) * 204833815245021128514800608870400 + (6764422386113469660065769937539 : Int) * 62510319593817483067260928) * (204833815245021128514800608870400 : Int) = (-48490971615276494320887830062461 : Int) * 62510319593817483067260928 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) = N3.frac (-48490971615276494320887830062461) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-17267310624580862532690946875 : Int) * 102416907622510564257400304435200 + (3382211193072426746215757567799 : Int) * 64010567264069102660875190272) * (102416907622510564257400304435200 : Int) = (-24245485806256953306089757432201 : Int) * 64010567264069102660875190272 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) = N3.frac (-24245485806256953306089757432201) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G006082P05.g.lo = N3.frac (56368656735) (1099511627776) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G006082P05.g.hi = N3.frac (28184328403) (549755813888) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G006082P05.l.lo = N3.frac (194489830253) (1099511627776) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G006082P05.l.hi = N3.frac (388979660895) (2199023255552) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G006082P05.a.lo = N3.frac (324491218943) (1099511627776) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G006082P05.a.hi = N3.frac (324491218945) (1099511627776) := by simp only [q11EdgeS005G006082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G006082PE.getD 5 dflt).g.lo = q11EdgeS005G006082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G006082PE.getD 5 dflt).g.lo = N3.frac (56368656735) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G006082PE.getD 5 dflt).g.hi = q11EdgeS005G006082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G006082PE.getD 5 dflt).g.hi = N3.frac (28184328403) (549755813888) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G006082PE.getD 5 dflt).l.lo = q11EdgeS005G006082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G006082PE.getD 5 dflt).l.lo = N3.frac (194489830253) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G006082PE.getD 5 dflt).l.hi = q11EdgeS005G006082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G006082PE.getD 5 dflt).l.hi = N3.frac (388979660895) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G006082PE.getD 5 dflt).a.lo = q11EdgeS005G006082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G006082PE.getD 5 dflt).a.lo = N3.frac (324491218943) (1099511627776) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G006082PE.getD 5 dflt).a.hi = q11EdgeS005G006082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G006082PE.getD 5 dflt).a.hi = N3.frac (324491218945) (1099511627776) := hBridge281.trans hBridge270
  have hInt283 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-2374959892471800000 : Int) * (388979660895 : Int) * (64010567264069102660875190272 : Int) = (-14434548337701662927347828125 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) = N3.frac (-14434548337701662927347828125) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-2374959892471800000 : Int) * (194489830253 : Int) * (32005283632034551330437595136 : Int) = (-7217274161633179915458834375 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) = N3.frac (-7217274161633179915458834375) (32005283632034551330437595136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (31383832365745198059 : Int) * (324491218943 : Int) * (409667630490042257029601217740800 : Int) = (10183778019463434716713867631637 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge297 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo) = N3.frac (10183778019463434716713867631637) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (31383832365745198059 : Int) * (324491218945 : Int) * (81933526098008451405920243548160 : Int) = (2036755603905240476289071605551 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge302 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi) = N3.frac (2036755603905240476289071605551) (81933526098008451405920243548160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-14434548337701662927347828125 : Int) * 409667630490042257029601217740800 + (10183778019463434716713867631637 : Int) * 64010567264069102660875190272) * (409667630490042257029601217740800 : Int) = (-82197331341827208018312232368363 : Int) * 64010567264069102660875190272 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) = N3.frac (-82197331341827208018312232368363) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-7217274161633179915458834375 : Int) * 81933526098008451405920243548160 + (2036755603905240476289071605551 : Int) * 32005283632034551330437595136) * (81933526098008451405920243548160 : Int) = (-16439466249875700107285544394449 : Int) * 32005283632034551330437595136 * 81933526098008451405920243548160 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) = N3.frac (-16439466249875700107285544394449) (81933526098008451405920243548160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G006082P06.g.lo = N3.frac (33932244635) (1099511627776) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G006082P06.g.hi = N3.frac (16966122449) (549755813888) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G006082P06.l.lo = N3.frac (332632731485) (2199023255552) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G006082P06.l.hi = N3.frac (332632733821) (2199023255552) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G006082P06.a.lo = N3.frac (13203350587) (68719476736) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G006082P06.a.hi = N3.frac (105626804697) (549755813888) := by simp only [q11EdgeS005G006082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G006082PE.getD 6 dflt).g.lo = q11EdgeS005G006082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G006082PE.getD 6 dflt).g.lo = N3.frac (33932244635) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G006082PE.getD 6 dflt).g.hi = q11EdgeS005G006082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G006082PE.getD 6 dflt).g.hi = N3.frac (16966122449) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G006082PE.getD 6 dflt).l.lo = q11EdgeS005G006082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G006082PE.getD 6 dflt).l.lo = N3.frac (332632731485) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G006082PE.getD 6 dflt).l.hi = q11EdgeS005G006082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G006082PE.getD 6 dflt).l.hi = N3.frac (332632733821) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G006082PE.getD 6 dflt).a.lo = q11EdgeS005G006082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G006082PE.getD 6 dflt).a.lo = N3.frac (13203350587) (68719476736) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G006082PE.getD 6 dflt).a.hi = q11EdgeS005G006082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G006082PE.getD 6 dflt).a.hi = N3.frac (105626804697) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-2374959892471800000 : Int) * (332632733821 : Int) * (64010567264069102660875190272 : Int) = (-12343584402314422361699184375 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) = N3.frac (-12343584402314422361699184375) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-2374959892471800000 : Int) * (332632731485 : Int) * (64010567264069102660875190272 : Int) = (-12343584315628386286478484375 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) = N3.frac (-12343584315628386286478484375) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (31383832365745198059 : Int) * (13203350587 : Int) * (25604226905627641064350076108800 : Int) = (414371741488571459484728910633 : Int) * 372590539418563145800 * 68719476736 := by decide +kernel
  have hBridge345 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo) = N3.frac (414371741488571459484728910633) (25604226905627641064350076108800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (31383832365745198059 : Int) * (105626804697 : Int) * (204833815245021128514800608870400 : Int) = (3314973931939955508243576483123 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi) = N3.frac (3314973931939955508243576483123) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-12343584402314422361699184375 : Int) * 25604226905627641064350076108800 + (414371741488571459484728910633 : Int) * 64010567264069102660875190272) * (25604226905627641064350076108800 : Int) = (-4523062019437197485194944839367 : Int) * 64010567264069102660875190272 * 25604226905627641064350076108800 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) = N3.frac (-4523062019437197485194944839367) (25604226905627641064350076108800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-12343584315628386286478484375 : Int) * 204833815245021128514800608870400 + (3314973931939955508243576483123 : Int) * 64010567264069102660875190272) * (204833815245021128514800608870400 : Int) = (-36184495878070880608487573516877 : Int) * 64010567264069102660875190272 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) = N3.frac (-36184495878070880608487573516877) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G006082P07.g.lo = N3.frac (14300494155) (1099511627776) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G006082P07.g.hi = N3.frac (14300494159) (1099511627776) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G006082P07.l.lo = N3.frac (74929831071) (549755813888) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G006082P07.l.hi = N3.frac (299719324309) (2199023255552) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G006082P07.a.lo = N3.frac (93307309271) (1099511627776) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G006082P07.a.hi = N3.frac (93307309273) (1099511627776) := by simp only [q11EdgeS005G006082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G006082PE.getD 7 dflt).g.lo = q11EdgeS005G006082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G006082PE.getD 7 dflt).g.lo = N3.frac (14300494155) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G006082PE.getD 7 dflt).g.hi = q11EdgeS005G006082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G006082PE.getD 7 dflt).g.hi = N3.frac (14300494159) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G006082PE.getD 7 dflt).l.lo = q11EdgeS005G006082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G006082PE.getD 7 dflt).l.lo = N3.frac (74929831071) (549755813888) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G006082PE.getD 7 dflt).l.hi = q11EdgeS005G006082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G006082PE.getD 7 dflt).l.hi = N3.frac (299719324309) (2199023255552) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G006082PE.getD 7 dflt).a.lo = q11EdgeS005G006082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G006082PE.getD 7 dflt).a.lo = N3.frac (93307309271) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G006082PE.getD 7 dflt).a.hi = q11EdgeS005G006082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G006082PE.getD 7 dflt).a.hi = N3.frac (93307309273) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-2374959892471800000 : Int) * (299719324309 : Int) * (64010567264069102660875190272 : Int) = (-11122208972384737372452909375 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge383 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) = N3.frac (-11122208972384737372452909375) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-2374959892471800000 : Int) * (74929831071 : Int) * (16002641816017275665218797568 : Int) = (-2780552242864254666114028125 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge388 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) = N3.frac (-2780552242864254666114028125) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (31383832365745198059 : Int) * (93307309271 : Int) * (409667630490042257029601217740800 : Int) = (2928340952659806781674261904989 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo) = N3.frac (2928340952659806781674261904989) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (31383832365745198059 : Int) * (93307309273 : Int) * (409667630490042257029601217740800 : Int) = (2928340952722574446405752301107 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi) = N3.frac (2928340952722574446405752301107) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-11122208972384737372452909375 : Int) * 409667630490042257029601217740800 + (2928340952659806781674261904989 : Int) * 64010567264069102660875190272) * (409667630490042257029601217740800 : Int) = (-68253796470602512402024358095011 : Int) * 64010567264069102660875190272 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) = N3.frac (-68253796470602512402024358095011) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-2780552242864254666114028125 : Int) * 409667630490042257029601217740800 + (2928340952722574446405752301107 : Int) * 16002641816017275665218797568) * (409667630490042257029601217740800 : Int) = (-68253796464602345006113367698893 : Int) * 16002641816017275665218797568 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) = N3.frac (-68253796464602345006113367698893) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G006082P08.g.lo = N3.frac (-4068047787) (1099511627776) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G006082P08.g.hi = N3.frac (-508505973) (137438953472) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G006082P08.l.lo = N3.frac (146222962989) (1099511627776) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G006082P08.l.hi = N3.frac (73111481499) (549755813888) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G006082P08.a.lo = N3.frac (-26822874151) (1099511627776) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G006082P08.a.hi = N3.frac (-26822874149) (1099511627776) := by simp only [q11EdgeS005G006082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G006082PE.getD 8 dflt).g.lo = q11EdgeS005G006082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G006082PE.getD 8 dflt).g.lo = N3.frac (-4068047787) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G006082PE.getD 8 dflt).g.hi = q11EdgeS005G006082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G006082PE.getD 8 dflt).g.hi = N3.frac (-508505973) (137438953472) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G006082PE.getD 8 dflt).l.lo = q11EdgeS005G006082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G006082PE.getD 8 dflt).l.lo = N3.frac (146222962989) (1099511627776) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G006082PE.getD 8 dflt).l.hi = q11EdgeS005G006082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G006082PE.getD 8 dflt).l.hi = N3.frac (73111481499) (549755813888) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G006082PE.getD 8 dflt).a.lo = q11EdgeS005G006082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G006082PE.getD 8 dflt).a.lo = N3.frac (-26822874151) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G006082PE.getD 8 dflt).a.hi = q11EdgeS005G006082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G006082PE.getD 8 dflt).a.hi = N3.frac (-26822874149) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-2374959892471800000 : Int) * (73111481499 : Int) * (16002641816017275665218797568 : Int) = (-2713075566239359923112940625 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge431 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) = N3.frac (-2713075566239359923112940625) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-2374959892471800000 : Int) * (146222962989 : Int) * (32005283632034551330437595136 : Int) = (-5426151132144741111347034375 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge436 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) = N3.frac (-5426151132144741111347034375) (32005283632034551330437595136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (31383832365745198059 : Int) * (-26822874151 : Int) * (409667630490042257029601217740800 : Int) = (-841804585922464050869126472909 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo) = N3.frac (-841804585922464050869126472909) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (31383832365745198059 : Int) * (-26822874149 : Int) * (409667630490042257029601217740800 : Int) = (-841804585859696386137636076791 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi) = N3.frac (-841804585859696386137636076791) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-2713075566239359923112940625 : Int) * 409667630490042257029601217740800 + (-841804585922464050869126472909 : Int) * 16002641816017275665218797568) * (409667630490042257029601217740800 : Int) = (-70296539081650078082560406472909 : Int) * 16002641816017275665218797568 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo)) = N3.frac (-70296539081650078082560406472909) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-5426151132144741111347034375 : Int) * 409667630490042257029601217740800 + (-841804585859696386137636076791 : Int) * 32005283632034551330437595136) * (409667630490042257029601217740800 : Int) = (-70296539077312382611379676076791 : Int) * 32005283632034551330437595136 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi)) = N3.frac (-70296539077312382611379676076791) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G006082F00.g.lo = N3.frac (358900798419) (549755813888) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G006082F00.g.hi = N3.frac (717801596843) (1099511627776) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G006082F00.l.lo = N3.frac (1595985919219) (2199023255552) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G006082F00.l.hi = N3.frac (1595985919221) (2199023255552) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G006082F00.a.lo = N3.frac (541667771439) (549755813888) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G006082F00.a.hi = N3.frac (33854235715) (34359738368) := by simp only [q11EdgeS005G006082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G006082FE.getD 0 dflt).g.lo = q11EdgeS005G006082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G006082FE.getD 0 dflt).g.lo = N3.frac (358900798419) (549755813888) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G006082FE.getD 0 dflt).g.hi = q11EdgeS005G006082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G006082FE.getD 0 dflt).g.hi = N3.frac (717801596843) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G006082FE.getD 0 dflt).l.lo = q11EdgeS005G006082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G006082FE.getD 0 dflt).l.lo = N3.frac (1595985919219) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G006082FE.getD 0 dflt).l.hi = q11EdgeS005G006082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G006082FE.getD 0 dflt).l.hi = N3.frac (1595985919221) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G006082FE.getD 0 dflt).a.lo = q11EdgeS005G006082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G006082FE.getD 0 dflt).a.lo = N3.frac (541667771439) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G006082FE.getD 0 dflt).a.hi = q11EdgeS005G006082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G006082FE.getD 0 dflt).a.hi = N3.frac (33854235715) (34359738368) := hBridge473.trans hBridge462
  have hInt475 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-2374959892471800000 : Int) * (1595985919221 : Int) * (64010567264069102660875190272 : Int) = (-59225039798431453762819809375 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) = N3.frac (-59225039798431453762819809375) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-2374959892471800000 : Int) * (1595985919219 : Int) * (64010567264069102660875190272 : Int) = (-59225039798357236266180065625 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) = N3.frac (-59225039798357236266180065625) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (31383832365745198059 : Int) * (541667771439 : Int) * (204833815245021128514800608870400 : Int) = (16999610536768360595134198436901 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge489 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo) = N3.frac (16999610536768360595134198436901) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (2560422690562764106435007610880 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (31383832365745198059 : Int) * (33854235715 : Int) * (2560422690562764106435007610880 : Int) = (212495131709996805343749295437 : Int) * 372590539418563145800 * 34359738368 := by decide +kernel
  have hBridge494 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi) = N3.frac (212495131709996805343749295437) (2560422690562764106435007610880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-59225039798431453762819809375 : Int) * 204833815245021128514800608870400 + (16999610536768360595134198436901 : Int) * 64010567264069102660875190272) * (204833815245021128514800608870400 : Int) = (-172520516818212291445889191563099 : Int) * 64010567264069102660875190272 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) = N3.frac (-172520516818212291445889191563099) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (2560422690562764106435007610880 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (2560422690562764106435007610880 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-59225039798357236266180065625 : Int) * 2560422690562764106435007610880 + (212495131709996805343749295437 : Int) * 64010567264069102660875190272) * (2560422690562764106435007610880 : Int) = (-2156506460224292645303453329563 : Int) * 64010567264069102660875190272 * 2560422690562764106435007610880 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) = N3.frac (-2156506460224292645303453329563) (2560422690562764106435007610880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G006082F01.g.lo = N3.frac (215038915115) (137438953472) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G006082F01.g.hi = N3.frac (860155660463) (549755813888) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G006082F01.l.lo = N3.frac (595090517559) (549755813888) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G006082F01.l.hi = N3.frac (1190181035119) (1099511627776) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G006082F01.a.lo = N3.frac (80649567147) (68719476736) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G006082F01.a.hi = N3.frac (645196537177) (549755813888) := by simp only [q11EdgeS005G006082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G006082FE.getD 1 dflt).g.lo = q11EdgeS005G006082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G006082FE.getD 1 dflt).g.lo = N3.frac (215038915115) (137438953472) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G006082FE.getD 1 dflt).g.hi = q11EdgeS005G006082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G006082FE.getD 1 dflt).g.hi = N3.frac (860155660463) (549755813888) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G006082FE.getD 1 dflt).l.lo = q11EdgeS005G006082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G006082FE.getD 1 dflt).l.lo = N3.frac (595090517559) (549755813888) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G006082FE.getD 1 dflt).l.hi = q11EdgeS005G006082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G006082FE.getD 1 dflt).l.hi = N3.frac (1190181035119) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G006082FE.getD 1 dflt).a.lo = q11EdgeS005G006082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G006082FE.getD 1 dflt).a.lo = N3.frac (80649567147) (68719476736) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G006082FE.getD 1 dflt).a.hi = q11EdgeS005G006082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G006082FE.getD 1 dflt).a.hi = N3.frac (645196537177) (549755813888) := hBridge521.trans hBridge510
  have hInt523 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-2374959892471800000 : Int) * (1190181035119 : Int) * (32005283632034551330437595136 : Int) = (-44166128487315560304955378125 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) = N3.frac (-44166128487315560304955378125) (32005283632034551330437595136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-2374959892471800000 : Int) * (595090517559 : Int) * (16002641816017275665218797568 : Int) = (-22083064243639225778317753125 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge532 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) = N3.frac (-22083064243639225778317753125) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (31383832365745198059 : Int) * (80649567147 : Int) * (25604226905627641064350076108800 : Int) = (2531092495711359213552134567673 : Int) * 372590539418563145800 * 68719476736 := by decide +kernel
  have hBridge537 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo) = N3.frac (2531092495711359213552134567673) (25604226905627641064350076108800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (31383832365745198059 : Int) * (645196537177 : Int) * (204833815245021128514800608870400 : Int) = (20248739965722257540782821739443 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi) = N3.frac (20248739965722257540782821739443) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-44166128487315560304955378125 : Int) * 25604226905627641064350076108800 + (2531092495711359213552134567673 : Int) * 32005283632034551330437595136) * (25604226905627641064350076108800 : Int) = (-32801810294141089030412167932327 : Int) * 32005283632034551330437595136 * 25604226905627641064350076108800 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) = N3.frac (-32801810294141089030412167932327) (25604226905627641064350076108800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-22083064243639225778317753125 : Int) * 204833815245021128514800608870400 + (20248739965722257540782821739443 : Int) * 16002641816017275665218797568) * (204833815245021128514800608870400 : Int) = (-262414482352859832421684418260557 : Int) * 16002641816017275665218797568 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) = N3.frac (-262414482352859832421684418260557) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G006082F02.g.lo = N3.frac (767195141601) (274877906944) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G006082F02.g.hi = N3.frac (3068780566411) (1099511627776) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G006082F02.l.lo = N3.frac (2989070917695) (2199023255552) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G006082F02.l.hi = N3.frac (2989070917697) (2199023255552) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G006082F02.a.lo = N3.frac (699908449283) (549755813888) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G006082F02.a.hi = N3.frac (174977112321) (137438953472) := by simp only [q11EdgeS005G006082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G006082FE.getD 2 dflt).g.lo = q11EdgeS005G006082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G006082FE.getD 2 dflt).g.lo = N3.frac (767195141601) (274877906944) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G006082FE.getD 2 dflt).g.hi = q11EdgeS005G006082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G006082FE.getD 2 dflt).g.hi = N3.frac (3068780566411) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G006082FE.getD 2 dflt).l.lo = q11EdgeS005G006082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G006082FE.getD 2 dflt).l.lo = N3.frac (2989070917695) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G006082FE.getD 2 dflt).l.hi = q11EdgeS005G006082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G006082FE.getD 2 dflt).l.hi = N3.frac (2989070917697) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G006082FE.getD 2 dflt).a.lo = q11EdgeS005G006082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G006082FE.getD 2 dflt).a.lo = N3.frac (699908449283) (549755813888) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G006082FE.getD 2 dflt).a.hi = q11EdgeS005G006082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G006082FE.getD 2 dflt).a.hi = N3.frac (174977112321) (137438953472) := hBridge569.trans hBridge558
  have hInt571 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-2374959892471800000 : Int) * (2989070917697 : Int) * (64010567264069102660875190272 : Int) = (-110920680395066432307710071875 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) = N3.frac (-110920680395066432307710071875) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-2374959892471800000 : Int) * (2989070917695 : Int) * (64010567264069102660875190272 : Int) = (-110920680394992214811070328125 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) = N3.frac (-110920680394992214811070328125) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (31383832365745198059 : Int) * (699908449283 : Int) * (204833815245021128514800608870400 : Int) = (21965809443666346862178391541697 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo) = N3.frac (21965809443666346862178391541697) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (31383832365745198059 : Int) * (174977112321 : Int) * (51208453811255282128700152217600 : Int) = (5491452360924432673636034184939 : Int) * 372590539418563145800 * 137438953472 := by decide +kernel
  have hBridge590 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi) = N3.frac (5491452360924432673636034184939) (51208453811255282128700152217600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-110920680395066432307710071875 : Int) * 204833815245021128514800608870400 + (21965809443666346862178391541697 : Int) * 64010567264069102660875190272) * (204833815245021128514800608870400 : Int) = (-332980367820546236522493838458303 : Int) * 64010567264069102660875190272 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) = N3.frac (-332980367820546236522493838458303) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-110920680394992214811070328125 : Int) * 51208453811255282128700152217600 + (5491452360924432673636034184939 : Int) * 64010567264069102660875190272) * (51208453811255282128700152217600 : Int) = (-83245091955069339175220228315061 : Int) * 64010567264069102660875190272 * 51208453811255282128700152217600 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) = N3.frac (-83245091955069339175220228315061) (51208453811255282128700152217600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G006082F03.g.lo = N3.frac (1172297388573) (274877906944) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G006082F03.g.hi = N3.frac (4689189554527) (1099511627776) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G006082F03.l.lo = N3.frac (1737972305201) (1099511627776) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G006082F03.l.hi = N3.frac (868986152625) (549755813888) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G006082F03.a.lo = N3.frac (1466235181231) (1099511627776) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G006082F03.a.hi = N3.frac (1466235181233) (1099511627776) := by simp only [q11EdgeS005G006082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G006082FE.getD 3 dflt).g.lo = q11EdgeS005G006082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G006082FE.getD 3 dflt).g.lo = N3.frac (1172297388573) (274877906944) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G006082FE.getD 3 dflt).g.hi = q11EdgeS005G006082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G006082FE.getD 3 dflt).g.hi = N3.frac (4689189554527) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G006082FE.getD 3 dflt).l.lo = q11EdgeS005G006082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G006082FE.getD 3 dflt).l.lo = N3.frac (1737972305201) (1099511627776) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G006082FE.getD 3 dflt).l.hi = q11EdgeS005G006082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G006082FE.getD 3 dflt).l.hi = N3.frac (868986152625) (549755813888) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G006082FE.getD 3 dflt).a.lo = q11EdgeS005G006082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G006082FE.getD 3 dflt).a.lo = N3.frac (1466235181231) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G006082FE.getD 3 dflt).a.hi = q11EdgeS005G006082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G006082FE.getD 3 dflt).a.hi = N3.frac (1466235181233) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-2374959892471800000 : Int) * (868986152625 : Int) * (16002641816017275665218797568 : Int) = (-32246988431214893489194921875 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge623 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) = N3.frac (-32246988431214893489194921875) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-2374959892471800000 : Int) * (1737972305201 : Int) * (32005283632034551330437595136 : Int) = (-64493976860611458310716121875 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge628 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) = N3.frac (-64493976860611458310716121875) (32005283632034551330437595136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (31383832365745198059 : Int) * (1466235181231 : Int) * (409667630490042257029601217740800 : Int) = (46016079136511733952405854430629 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo) = N3.frac (46016079136511733952405854430629) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (31383832365745198059 : Int) * (1466235181233 : Int) * (409667630490042257029601217740800 : Int) = (46016079136574501617137344826747 : Int) * 372590539418563145800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi) = N3.frac (46016079136574501617137344826747) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-32246988431214893489194921875 : Int) * 409667630490042257029601217740800 + (46016079136511733952405854430629 : Int) * 16002641816017275665218797568) * (409667630490042257029601217740800 : Int) = (-779506824702589539370984145569371 : Int) * 16002641816017275665218797568 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)) = N3.frac (-779506824702589539370984145569371) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-64493976860611458310716121875 : Int) * 409667630490042257029601217740800 + (46016079136574501617137344826747 : Int) * 32005283632034551330437595136) * (409667630490042257029601217740800 : Int) = (-779506824679252164760029015173253 : Int) * 32005283632034551330437595136 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)) = N3.frac (-779506824679252164760029015173253) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G006082F04.g.lo = N3.frac (816349651917) (137438953472) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G006082F04.g.hi = N3.frac (6530797215345) (1099511627776) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G006082F04.l.lo = N3.frac (3878786436383) (2199023255552) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G006082F04.l.hi = N3.frac (3878786436385) (2199023255552) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G006082F04.a.lo = N3.frac (94408599075) (68719476736) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G006082F04.a.hi = N3.frac (755268792601) (549755813888) := by simp only [q11EdgeS005G006082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G006082FE.getD 4 dflt).g.lo = q11EdgeS005G006082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G006082FE.getD 4 dflt).g.lo = N3.frac (816349651917) (137438953472) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G006082FE.getD 4 dflt).g.hi = q11EdgeS005G006082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G006082FE.getD 4 dflt).g.hi = N3.frac (6530797215345) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G006082FE.getD 4 dflt).l.lo = q11EdgeS005G006082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G006082FE.getD 4 dflt).l.lo = N3.frac (3878786436383) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G006082FE.getD 4 dflt).l.hi = q11EdgeS005G006082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G006082FE.getD 4 dflt).l.hi = N3.frac (3878786436385) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G006082FE.getD 4 dflt).a.lo = q11EdgeS005G006082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G006082FE.getD 4 dflt).a.lo = N3.frac (94408599075) (68719476736) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G006082FE.getD 4 dflt).a.hi = q11EdgeS005G006082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G006082FE.getD 4 dflt).a.hi = N3.frac (755268792601) (549755813888) := hBridge665.trans hBridge654
  have hInt667 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-2374959892471800000 : Int) * (3878786436385 : Int) * (64010567264069102660875190272 : Int) = (-143936909654343686111038171875 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.hi) = N3.frac (-143936909654343686111038171875) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-2374959892471800000 : Int) * (3878786436383 : Int) * (64010567264069102660875190272 : Int) = (-143936909654269468614398428125 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.lo) = N3.frac (-143936909654269468614398428125) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (1024169076225105642574003044352 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (31383832365745198059 : Int) * (94408599075 : Int) * (1024169076225105642574003044352 : Int) = (118516145890185886686343967817 : Int) * 372590539418563145800 * 68719476736 := by decide +kernel
  have hBridge681 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.lo) = N3.frac (118516145890185886686343967817) (1024169076225105642574003044352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (31383832365745198059 : Int) * (755268792601 : Int) * (204833815245021128514800608870400 : Int) = (23703229178068561169634538761459 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.hi) = N3.frac (23703229178068561169634538761459) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (1024169076225105642574003044352 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (1024169076225105642574003044352 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-143936909654343686111038171875 : Int) * 1024169076225105642574003044352 + (118516145890185886686343967817 : Int) * 64010567264069102660875190272) * (1024169076225105642574003044352 : Int) = (-2184474408579313091090266782183 : Int) * 64010567264069102660875190272 * 1024169076225105642574003044352 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.lo)) = N3.frac (-2184474408579313091090266782183) (1024169076225105642574003044352) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-143936909654269468614398428125 : Int) * 204833815245021128514800608870400 + (23703229178068561169634538761459 : Int) * 64010567264069102660875190272) * (204833815245021128514800608870400 : Int) = (-436894881715593738396440431238541 : Int) * 64010567264069102660875190272 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.hi)) = N3.frac (-436894881715593738396440431238541) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G006082E0.g.lo = N3.frac (47015598241) (137438953472) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G006082E0.g.hi = N3.frac (188062393197) (549755813888) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G006082E0.l.lo = N3.frac (1131116159503) (2199023255552) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G006082E0.l.hi = N3.frac (282779040065) (549755813888) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G006082E0.a.lo = N3.frac (450429840881) (549755813888) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G006082E0.a.hi = N3.frac (225214920441) (274877906944) := by simp only [q11EdgeS005G006082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-2374959892471800000 : Int) * (282779040065 : Int) * (16002641816017275665218797568 : Int) = (-10493576227907050376291671875 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge707 : (q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) = N3.frac (-10493576227907050376291671875) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-2374959892471800000 : Int) * (1131116159503 : Int) * (64010567264069102660875190272 : Int) = (-41974304883536879027023678125 : Int) * 1862952697092815729 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) = N3.frac (-41974304883536879027023678125) (64010567264069102660875190272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (31383832365745198059 : Int) * (450429840881 : Int) * (204833815245021128514800608870400 : Int) = (14136214618738587356705200049979 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge717 : (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo) = N3.frac (14136214618738587356705200049979) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (31383832365745198059 : Int) * (225214920441 : Int) * (102416907622510564257400304435200 : Int) = (7068107309384985594535472624019 : Int) * 372590539418563145800 * 274877906944 := by decide +kernel
  have hBridge722 : (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi) = N3.frac (7068107309384985594535472624019) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-10493576227907050376291671875 : Int) * 204833815245021128514800608870400 + (14136214618738587356705200049979 : Int) * 16002641816017275665218797568) * (204833815245021128514800608870400 : Int) = (-120181561098471657459828199950021 : Int) * 16002641816017275665218797568 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)) = N3.frac (-120181561098471657459828199950021) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (64010567264069102660875190272 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-41974304883536879027023678125 : Int) * 102416907622510564257400304435200 + (7068107309384985594535472624019 : Int) * 64010567264069102660875190272) * (102416907622510564257400304435200 : Int) = (-60090780504274020848702412375981 : Int) * 64010567264069102660875190272 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)) = N3.frac (-60090780504274020848702412375981) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G006082E2.g.lo = N3.frac (-86017450305) (549755813888) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G006082E2.g.hi = N3.frac (-86017450303) (549755813888) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G006082E2.l.lo = N3.frac (355460866169) (1099511627776) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G006082E2.l.hi = N3.frac (177730433085) (549755813888) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G006082E2.a.lo = N3.frac (-328752789599) (549755813888) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G006082E2.a.hi = N3.frac (-164376394799) (274877906944) := by simp only [q11EdgeS005G006082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-2374959892471800000 : Int) * (177730433085 : Int) * (16002641816017275665218797568 : Int) = (-6595353910133094455460984375 : Int) * 1862952697092815729 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) = N3.frac (-6595353910133094455460984375) (16002641816017275665218797568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-2374959892471800000 : Int) * (355460866169 : Int) * (32005283632034551330437595136 : Int) = (-13190707820229080162602096875 : Int) * 1862952697092815729 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) = N3.frac (-13190707820229080162602096875) (32005283632034551330437595136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (31383832365745198059 : Int) * (-328752789599 : Int) * (204833815245021128514800608870400 : Int) = (-10317522438546117512335010188341 : Int) * 372590539418563145800 * 549755813888 := by decide +kernel
  have hBridge753 : (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo) = N3.frac (-10317522438546117512335010188341) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (372590539418563145800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (31383832365745198059 : Int) * (-164376394799 : Int) * (102416907622510564257400304435200 : Int) = (-5158761219257366839984632495141 : Int) * 372590539418563145800 * 274877906944 := by decide +kernel
  have hBridge758 : (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi) = N3.frac (-5158761219257366839984632495141) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (16002641816017275665218797568 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-6595353910133094455460984375 : Int) * 204833815245021128514800608870400 + (-10317522438546117512335010188341 : Int) * 16002641816017275665218797568) * (204833815245021128514800608870400 : Int) = (-94738052488249726542235610188341 : Int) * 16002641816017275665218797568 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo)) = N3.frac (-94738052488249726542235610188341) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (32005283632034551330437595136 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-13190707820229080162602096875 : Int) * 102416907622510564257400304435200 + (-5158761219257366839984632495141 : Int) * 32005283632034551330437595136) * (102416907622510564257400304435200 : Int) = (-47369026243990423360311342495141 : Int) * 32005283632034551330437595136 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi)) = N3.frac (-47369026243990423360311342495141) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-187303029857012383663162639266903 : Int) * 409667630490042257029601217740800 - (-161777794516063911001921172472831 : Int) * 409667630490042257029601217740800) * (51208453811255282128700152217600 : Int) = (-3190654417618559082655183349259 : Int) * 409667630490042257029601217740800 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))) = N3.frac (-3190654417618559082655183349259) (51208453811255282128700152217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-37460605971294924803987357774157 : Int) * 409667630490042257029601217740800 - (-161777794516601670645147022868949 : Int) * 81933526098008451405920243548160) * (102416907622510564257400304435200 : Int) = (-6381308834968238343697441500459 : Int) * 81933526098008451405920243548160 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))) = N3.frac (-6381308834968238343697441500459) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-3190654417618559082655183349259 : Int) * (1600264181601727566521879756800000000000000 : Int) = (-7444860307776637859528761148271 : Int) * 93750000000 * 51208453811255282128700152217600 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)))) = N3.frac (-7444860307776637859528761148271) (1600264181601727566521879756800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (3200528363203455133043759513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-6381308834968238343697441500459 : Int) * (3200528363203455133043759513600000000000000 : Int) = (-14889720614925889468627363501071 : Int) * 93750000000 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)))) = N3.frac (-14889720614925889468627363501071) (3200528363203455133043759513600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 1600264181601727566521879756800000000000000 + (-7444860307776637859528761148271 : Int) * 1) * (1600264181601727566521879756800000000000000 : Int) = (-7444860307776637859528761148271 : Int) * 1 * 1600264181601727566521879756800000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) = N3.frac (-7444860307776637859528761148271) (1600264181601727566521879756800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (3200528363203455133043759513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (3200528363203455133043759513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 3200528363203455133043759513600000000000000 + (-14889720614925889468627363501071 : Int) * 1) * (3200528363203455133043759513600000000000000 : Int) = (-14889720614925889468627363501071 : Int) * 1 * 3200528363203455133043759513600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) = N3.frac (-14889720614925889468627363501071) (3200528363203455133043759513600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-161777794516601670645147022868949 : Int) * 102416907622510564257400304435200 - (-34422705963917487584525709363507 : Int) * 409667630490042257029601217740800) * (409667630490042257029601217740800 : Int) = (-24086970660931720307044185414921 : Int) * 409667630490042257029601217740800 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))) = N3.frac (-24086970660931720307044185414921) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-161777794516063911001921172472831 : Int) * 204833815245021128514800608870400 - (-68845411928103854990664343925073 : Int) * 409667630490042257029601217740800) * (81933526098008451405920243548160 : Int) = (-4817394131971240204118496924537 : Int) * 409667630490042257029601217740800 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))) = N3.frac (-4817394131971240204118496924537) (81933526098008451405920243548160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-24086970660931720307044185414921 : Int) * (1 : Int) = (0 : Int) * 1 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-4817394131971240204118496924537 : Int) * (1 : Int) = (0 : Int) * 1 * 81933526098008451405920243548160 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-7444860307776637859528761148271 : Int) * 1 + (0 : Int) * 1600264181601727566521879756800000000000000) * (1600264181601727566521879756800000000000000 : Int) = (-7444860307776637859528761148271 : Int) * 1600264181601727566521879756800000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) = N3.frac (-7444860307776637859528761148271) (1600264181601727566521879756800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (3200528363203455133043759513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (3200528363203455133043759513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-14889720614925889468627363501071 : Int) * 1 + (0 : Int) * 3200528363203455133043759513600000000000000) * (3200528363203455133043759513600000000000000 : Int) = (-14889720614925889468627363501071 : Int) * 3200528363203455133043759513600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) = N3.frac (-14889720614925889468627363501071) (3200528363203455133043759513600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-68845411928103854990664343925073 : Int) * 409667630490042257029601217740800 - (-115797919242968960854259344747341 : Int) * 204833815245021128514800608870400) * (81933526098008451405920243548160 : Int) = (-4378580922647749825413868620561 : Int) * 204833815245021128514800608870400 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))) = N3.frac (-4378580922647749825413868620561) (81933526098008451405920243548160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-34422705963917487584525709363507 : Int) * 409667630490042257029601217740800 - (-115797919243506720497485195143459 : Int) * 102416907622510564257400304435200) * (409667630490042257029601217740800 : Int) = (-21892904612163229840617642310569 : Int) * 102416907622510564257400304435200 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))) = N3.frac (-21892904612163229840617642310569) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (409667630490042257029601217740800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-4378580922647749825413868620561 : Int) * (409667630490042257029601217740800000000000 : Int) = (-6287797284041760113081715239053109489311 : Int) * 15000000000 * 81933526098008451405920243548160 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)))) = N3.frac (-6287797284041760113081715239053109489311) (409667630490042257029601217740800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (2048338152450211285148006088704000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-21892904612163229840617642310569 : Int) * (2048338152450211285148006088704000000000000 : Int) = (-31438986418664316777680352740093225629319 : Int) * 15000000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)))) = N3.frac (-31438986418664316777680352740093225629319) (2048338152450211285148006088704000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (409667630490042257029601217740800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (51208453811255282128700152217600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-7444860307776637859528761148271 : Int) * 409667630490042257029601217740800000000000 + (-6287797284041760113081715239053109489311 : Int) * 1600264181601727566521879756800000000000000) * (51208453811255282128700152217600000000000000 : Int) = (-785974660743455543984066816386559042908547 : Int) * 1600264181601727566521879756800000000000000 * 409667630490042257029601217740800000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) = N3.frac (-785974660743455543984066816386559042908547) (51208453811255282128700152217600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (3200528363203455133043759513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (2048338152450211285148006088704000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (51208453811255282128700152217600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-14889720614925889468627363501071 : Int) * 2048338152450211285148006088704000000000000 + (-31438986418664316777680352740093225629319 : Int) * 3200528363203455133043759513600000000000000) * (51208453811255282128700152217600000000000000 : Int) = (-785974660704843449280823050000368456750111 : Int) * 3200528363203455133043759513600000000000000 * 2048338152450211285148006088704000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) = N3.frac (-785974660704843449280823050000368456750111) (51208453811255282128700152217600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-115797919243506720497485195143459 : Int) * 102416907622510564257400304435200 - (-24245485806256953306089757432201 : Int) * 409667630490042257029601217740800) * (81933526098008451405920243548160 : Int) = (-3763195203695781454625233082931 : Int) * 409667630490042257029601217740800 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))) = N3.frac (-3763195203695781454625233082931) (81933526098008451405920243548160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-115797919242968960854259344747341 : Int) * 204833815245021128514800608870400 - (-48490971615276494320887830062461 : Int) * 409667630490042257029601217740800) * (409667630490042257029601217740800 : Int) = (-18815976012415972212483684622419 : Int) * 409667630490042257029601217740800 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))) = N3.frac (-18815976012415972212483684622419) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (10241690762251056425740030443520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-3763195203695781454625233082931 : Int) * (10241690762251056425740030443520000000000000 : Int) = (-259584119505496292142824806075546540874833 : Int) * 375000000000 * 81933526098008451405920243548160 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)))) = N3.frac (-259584119505496292142824806075546540874833) (10241690762251056425740030443520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (51208453811255282128700152217600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-18815976012415972212483684622419 : Int) * (51208453811255282128700152217600000000000000 : Int) = (-1297920597109261949329162328432124670135217 : Int) * 375000000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)))) = N3.frac (-1297920597109261949329162328432124670135217) (51208453811255282128700152217600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (51208453811255282128700152217600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (10241690762251056425740030443520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (6401056726406910266087519027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-785974660743455543984066816386559042908547 : Int) * 10241690762251056425740030443520000000000000 + (-259584119505496292142824806075546540874833 : Int) * 51208453811255282128700152217600000000000000) * (6401056726406910266087519027200000000000000 : Int) = (-260486907283867125587273855845536468410339 : Int) * 51208453811255282128700152217600000000000000 * 10241690762251056425740030443520000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) = N3.frac (-260486907283867125587273855845536468410339) (6401056726406910266087519027200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (51208453811255282128700152217600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (51208453811255282128700152217600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (3200528363203455133043759513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-785974660704843449280823050000368456750111 : Int) * 51208453811255282128700152217600000000000000 + (-1297920597109261949329162328432124670135217 : Int) * 51208453811255282128700152217600000000000000) * (3200528363203455133043759513600000000000000 : Int) = (-130243453613381587413124086152030820430333 : Int) * 51208453811255282128700152217600000000000000 * 51208453811255282128700152217600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) = N3.frac (-130243453613381587413124086152030820430333) (3200528363203455133043759513600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-48490971615276494320887830062461 : Int) * 81933526098008451405920243548160 - (-16439466249875700107285544394449 : Int) * 204833815245021128514800608870400) * (409667630490042257029601217740800 : Int) = (-14784611981174488105347938152677 : Int) * 204833815245021128514800608870400 * 81933526098008451405920243548160 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))) = N3.frac (-14784611981174488105347938152677) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-24245485806256953306089757432201 : Int) * 409667630490042257029601217740800 - (-82197331341827208018312232368363 : Int) * 102416907622510564257400304435200) * (409667630490042257029601217740800 : Int) = (-14784611883200605206046797360441 : Int) * 102416907622510564257400304435200 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))) = N3.frac (-14784611883200605206046797360441) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (1024169076225105642574003044352000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-14784611981174488105347938152677 : Int) * (1024169076225105642574003044352000000000000 : Int) = (-25710853401100656723719827132535604993883 : Int) * 7500000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)))) = N3.frac (-25710853401100656723719827132535604993883) (1024169076225105642574003044352000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (1024169076225105642574003044352000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-14784611883200605206046797360441 : Int) * (1024169076225105642574003044352000000000000 : Int) = (-25710853230721336416361600391590334764039 : Int) * 7500000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)))) = N3.frac (-25710853230721336416361600391590334764039) (1024169076225105642574003044352000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (6401056726406910266087519027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (1024169076225105642574003044352000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-260486907283867125587273855845536468410339 : Int) * 1024169076225105642574003044352000000000000 + (-25710853401100656723719827132535604993883 : Int) * 6401056726406910266087519027200000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-1684718964162984920442091101695535998488431 : Int) * 6401056726406910266087519027200000000000000 * 1024169076225105642574003044352000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) = N3.frac (-1684718964162984920442091101695535998488431) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (3200528363203455133043759513600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (1024169076225105642574003044352000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-130243453613381587413124086152030820430333 : Int) * 1024169076225105642574003044352000000000000 + (-25710853230721336416361600391590334764039 : Int) * 3200528363203455133043759513600000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-1684718959675086109714032699006004932543639 : Int) * 3200528363203455133043759513600000000000000 * 1024169076225105642574003044352000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) = N3.frac (-1684718959675086109714032699006004932543639) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-82197331341827208018312232368363 : Int) * 204833815245021128514800608870400 - (-36184495878070880608487573516877 : Int) * 409667630490042257029601217740800) * (409667630490042257029601217740800 : Int) = (-9828339585685446801337085334609 : Int) * 409667630490042257029601217740800 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))) = N3.frac (-9828339585685446801337085334609) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-16439466249875700107285544394449 : Int) * 25604226905627641064350076108800 - (-4523062019437197485194944839367 : Int) * 81933526098008451405920243548160) * (409667630490042257029601217740800 : Int) = (-9828338938383340773308604542373 : Int) * 81933526098008451405920243548160 * 25604226905627641064350076108800 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))) = N3.frac (-9828338938383340773308604542373) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-9828339585685446801337085334609 : Int) * (12802113452813820532175038054400000000000000 : Int) = (-263447664776069134859966789634686666528793 : Int) * 93750000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)))) = N3.frac (-263447664776069134859966789634686666528793) (12802113452813820532175038054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-9828338938383340773308604542373 : Int) * (12802113452813820532175038054400000000000000 : Int) = (-263447647425200582649424721876345212491021 : Int) * 93750000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)))) = N3.frac (-263447647425200582649424721876345212491021) (12802113452813820532175038054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-1684718964162984920442091101695535998488431 : Int) * 12802113452813820532175038054400000000000000 + (-263447664776069134859966789634686666528793 : Int) * 25604226905627641064350076108800000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-2211614293715123190162024680964909331546017 : Int) * 25604226905627641064350076108800000000000000 * 12802113452813820532175038054400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))))) = N3.frac (-2211614293715123190162024680964909331546017) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-1684718959675086109714032699006004932543639 : Int) * 12802113452813820532175038054400000000000000 + (-263447647425200582649424721876345212491021 : Int) * 25604226905627641064350076108800000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-2211614254525487275012882142758695357525681 : Int) * 25604226905627641064350076108800000000000000 * 12802113452813820532175038054400000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))))) = N3.frac (-2211614254525487275012882142758695357525681) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-4523062019437197485194944839367 : Int) * 409667630490042257029601217740800 - (-68253796464602345006113367698893 : Int) * 25604226905627641064350076108800) * (409667630490042257029601217740800 : Int) = (-4115195846392814757005749730979 : Int) * 25604226905627641064350076108800 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi))) = N3.frac (-4115195846392814757005749730979) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-36184495878070880608487573516877 : Int) * 409667630490042257029601217740800 - (-68253796470602512402024358095011 : Int) * 204833815245021128514800608870400) * (409667630490042257029601217740800 : Int) = (-4115195285539248814950788938743 : Int) * 204833815245021128514800608870400 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo))) = N3.frac (-4115195285539248814950788938743) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-4115195846392814757005749730979 : Int) * (12802113452813820532175038054400000000000000 : Int) = (-128599870198403729207632074174091833423007 : Int) * 93750000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)))) = N3.frac (-128599870198403729207632074174091833423007) (12802113452813820532175038054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-4115195285539248814950788938743 : Int) * (12802113452813820532175038054400000000000000 : Int) = (-128599852671729793705365738064068487020419 : Int) * 93750000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)))) = N3.frac (-128599852671729793705365738064068487020419) (12802113452813820532175038054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-2211614293715123190162024680964909331546017 : Int) * 12802113452813820532175038054400000000000000 + (-128599870198403729207632074174091833423007 : Int) * 25604226905627641064350076108800000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-2468814034111930648577288829313092998392031 : Int) * 25604226905627641064350076108800000000000000 * 12802113452813820532175038054400000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi))))) = N3.frac (-2468814034111930648577288829313092998392031) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-2211614254525487275012882142758695357525681 : Int) * 12802113452813820532175038054400000000000000 + (-128599852671729793705365738064068487020419 : Int) * 25604226905627641064350076108800000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-2468813959868946862423613618886832331566519 : Int) * 25604226905627641064350076108800000000000000 * 12802113452813820532175038054400000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo))))) = N3.frac (-2468813959868946862423613618886832331566519) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (20483381524502112851480060887040 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-68253796470602512402024358095011 : Int) * 409667630490042257029601217740800 - (-70296539077312382611379676076791 : Int) * 409667630490042257029601217740800) * (20483381524502112851480060887040 : Int) = (102137130335493510467765899089 : Int) * 409667630490042257029601217740800 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))) = N3.frac (102137130335493510467765899089) (20483381524502112851480060887040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (1600264181601727566521879756800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-68253796464602345006113367698893 : Int) * 409667630490042257029601217740800 - (-70296539081650078082560406472909 : Int) * 409667630490042257029601217740800) * (1600264181601727566521879756800 : Int) = (7979463347842707329871245211 : Int) * 409667630490042257029601217740800 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))) = N3.frac (7979463347842707329871245211) (1600264181601727566521879756800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (20483381524502112851480060887040 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (640105672640691026608751902720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (102137130335493510467765899089 : Int) * (640105672640691026608751902720000000000000 : Int) = (3191785322950126492005853176375328033637 : Int) * 93750000000 * 20483381524502112851480060887040 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi)))) = N3.frac (3191785322950126492005853176375328033637) (640105672640691026608751902720000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (1600264181601727566521879756800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (50008255675053986453808742400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (7979463347842707329871245211 : Int) * (50008255675053986453808742400000000000000 : Int) = (249358229617424782942528843733792918263 : Int) * 93750000000 * 1600264181601727566521879756800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo)))) = N3.frac (249358229617424782942528843733792918263) (50008255675053986453808742400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (640105672640691026608751902720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-2468814034111930648577288829313092998392031 : Int) * 640105672640691026608751902720000000000000 + (3191785322950126492005853176375328033637 : Int) * 25604226905627641064350076108800000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-2341142621193925588897054702258079877046551 : Int) * 25604226905627641064350076108800000000000000 * 640105672640691026608751902720000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))))) = N3.frac (-2341142621193925588897054702258079877046551) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (50008255675053986453808742400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-2468813959868946862423613618886832331566519 : Int) * 50008255675053986453808742400000000000000 + (249358229617424782942528843733792918263 : Int) * 25604226905627641064350076108800000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-2341142546304825373557038850895130357415863 : Int) * 25604226905627641064350076108800000000000000 * 50008255675053986453808742400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))))) = N3.frac (-2341142546304825373557038850895130357415863) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (2560422690562764106435007610880 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-32801810294141089030412167932327 : Int) * 2560422690562764106435007610880 - (-2156506460224292645303453329563 : Int) * 25604226905627641064350076108800) * (25604226905627641064350076108800 : Int) = (-11236745691898162577377634636697 : Int) * 25604226905627641064350076108800 * 2560422690562764106435007610880 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi))) = N3.frac (-11236745691898162577377634636697) (25604226905627641064350076108800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-262414482352859832421684418260557 : Int) * 204833815245021128514800608870400 - (-172520516818212291445889191563099 : Int) * 204833815245021128514800608870400) * (102416907622510564257400304435200 : Int) = (-44946982767323770487897613348729 : Int) * 204833815245021128514800608870400 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo))) = N3.frac (-44946982767323770487897613348729) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-11236745691898162577377634636697 : Int) * (1600264181601727566521879756800000000000000 : Int) = (-546514636397277237178933574593460236069109 : Int) * 187500000000 * 25604226905627641064350076108800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)))) = N3.frac (-546514636397277237178933574593460236069109) (1600264181601727566521879756800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (6401056726406910266087519027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-44946982767323770487897613348729 : Int) * (6401056726406910266087519027200000000000000 : Int) = (-2186058545576031607466541209230860213968213 : Int) * 187500000000 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)))) = N3.frac (-2186058545576031607466541209230860213968213) (6401056726406910266087519027200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 1600264181601727566521879756800000000000000 + (-546514636397277237178933574593460236069109 : Int) * 1) * (1600264181601727566521879756800000000000000 : Int) = (-546514636397277237178933574593460236069109 : Int) * 1 * 1600264181601727566521879756800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi))))) = N3.frac (-546514636397277237178933574593460236069109) (1600264181601727566521879756800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (6401056726406910266087519027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (6401056726406910266087519027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 6401056726406910266087519027200000000000000 + (-2186058545576031607466541209230860213968213 : Int) * 1) * (6401056726406910266087519027200000000000000 : Int) = (-2186058545576031607466541209230860213968213 : Int) * 1 * 6401056726406910266087519027200000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo))))) = N3.frac (-2186058545576031607466541209230860213968213) (6401056726406910266087519027200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-332980367820546236522493838458303 : Int) * 204833815245021128514800608870400 - (-262414482352859832421684418260557 : Int) * 204833815245021128514800608870400) * (102416907622510564257400304435200 : Int) = (-35282942733843202050404710098873 : Int) * 204833815245021128514800608870400 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi))) = N3.frac (-35282942733843202050404710098873) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (25604226905627641064350076108800 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-83245091955069339175220228315061 : Int) * 25604226905627641064350076108800 - (-32801810294141089030412167932327 : Int) * 51208453811255282128700152217600) * (51208453811255282128700152217600 : Int) = (-17641471366787161114395892450407 : Int) * 51208453811255282128700152217600 * 25604226905627641064350076108800 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo))) = N3.frac (-17641471366787161114395892450407) (51208453811255282128700152217600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (10241690762251056425740030443520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-35282942733843202050404710098873 : Int) * (10241690762251056425740030443520000000000000 : Int) = (-766908485885484548839939341195334667112071 : Int) * 300000000000 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)))) = N3.frac (-766908485885484548839939341195334667112071) (10241690762251056425740030443520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (5120845381125528212870015221760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-17641471366787161114395892450407 : Int) * (5120845381125528212870015221760000000000000 : Int) = (-383454242939820094452813249238819088518489 : Int) * 300000000000 * 51208453811255282128700152217600 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)))) = N3.frac (-383454242939820094452813249238819088518489) (5120845381125528212870015221760000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (1600264181601727566521879756800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (10241690762251056425740030443520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (51208453811255282128700152217600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-546514636397277237178933574593460236069109 : Int) * 10241690762251056425740030443520000000000000 + (-766908485885484548839939341195334667112071 : Int) * 1600264181601727566521879756800000000000000) * (51208453811255282128700152217600000000000000 : Int) = (-21323010794140294333925571092967400889771843 : Int) * 1600264181601727566521879756800000000000000 * 10241690762251056425740030443520000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi))))) = N3.frac (-21323010794140294333925571092967400889771843) (51208453811255282128700152217600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (6401056726406910266087519027200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (5120845381125528212870015221760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-2186058545576031607466541209230860213968213 : Int) * 5120845381125528212870015221760000000000000 + (-383454242939820094452813249238819088518489 : Int) * 6401056726406910266087519027200000000000000) * (25604226905627641064350076108800000000000000 : Int) = (-10661505397003226902130231083117536298465297 : Int) * 6401056726406910266087519027200000000000000 * 5120845381125528212870015221760000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo))))) = N3.frac (-10661505397003226902130231083117536298465297) (25604226905627641064350076108800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (51208453811255282128700152217600 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-779506824702589539370984145569371 : Int) * 51208453811255282128700152217600 - (-83245091955069339175220228315061 : Int) * 409667630490042257029601217740800) * (409667630490042257029601217740800 : Int) = (-113546089062034825969222319048883 : Int) * 409667630490042257029601217740800 * 51208453811255282128700152217600 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi))) = N3.frac (-113546089062034825969222319048883) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-779506824679252164760029015173253 : Int) * 204833815245021128514800608870400 - (-332980367820546236522493838458303 : Int) * 409667630490042257029601217740800) * (409667630490042257029601217740800 : Int) = (-113546089038159691715041338256647 : Int) * 409667630490042257029601217740800 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo))) = N3.frac (-113546089038159691715041338256647) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-113546089062034825969222319048883 : Int) * (204833815245021128514800608870400000000000000 : Int) = (-253114510601775126822931566604696827966087 : Int) * 500000000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)))) = N3.frac (-253114510601775126822931566604696827966087) (204833815245021128514800608870400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-113546089038159691715041338256647 : Int) * (204833815245021128514800608870400000000000000 : Int) = (-253114510548553188734010840491624079331083 : Int) * 500000000000 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)))) = N3.frac (-253114510548553188734010840491624079331083) (204833815245021128514800608870400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (51208453811255282128700152217600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-21323010794140294333925571092967400889771843 : Int) * 204833815245021128514800608870400000000000000 + (-253114510601775126822931566604696827966087 : Int) * 51208453811255282128700152217600000000000000) * (204833815245021128514800608870400000000000000 : Int) = (-85545157687162952462525215938474300387053459 : Int) * 51208453811255282128700152217600000000000000 * 204833815245021128514800608870400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi))))) = N3.frac (-85545157687162952462525215938474300387053459) (204833815245021128514800608870400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-10661505397003226902130231083117536298465297 : Int) * 204833815245021128514800608870400000000000000 + (-253114510548553188734010840491624079331083 : Int) * 25604226905627641064350076108800000000000000) * (204833815245021128514800608870400000000000000 : Int) = (-85545157686574368405775859505431914467053459 : Int) * 25604226905627641064350076108800000000000000 * 204833815245021128514800608870400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo))))) = N3.frac (-85545157686574368405775859505431914467053459) (204833815245021128514800608870400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (1024169076225105642574003044352 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-2184474408579313091090266782183 : Int) * 409667630490042257029601217740800 - (-779506824679252164760029015173253 : Int) * 1024169076225105642574003044352) * (409667630490042257029601217740800 : Int) = (-94282938752473071676077697699947 : Int) * 1024169076225105642574003044352 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi))) = N3.frac (-94282938752473071676077697699947) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-436894881715593738396440431238541 : Int) * 409667630490042257029601217740800 - (-779506824702589539370984145569371 : Int) * 204833815245021128514800608870400) * (409667630490042257029601217740800 : Int) = (-94282938728597937421896716907711 : Int) * 204833815245021128514800608870400 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo))) = N3.frac (-94282938728597937421896716907711) (409667630490042257029601217740800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-94282938752473071676077697699947 : Int) * (1 : Int) = (0 : Int) * 1 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-94282938728597937421896716907711 : Int) * (1 : Int) = (0 : Int) * 1 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-85545157687162952462525215938474300387053459 : Int) * 1 + (0 : Int) * 204833815245021128514800608870400000000000000) * (204833815245021128514800608870400000000000000 : Int) = (-85545157687162952462525215938474300387053459 : Int) * 204833815245021128514800608870400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi))))) = N3.frac (-85545157687162952462525215938474300387053459) (204833815245021128514800608870400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-85545157686574368405775859505431914467053459 : Int) * 1 + (0 : Int) * 204833815245021128514800608870400000000000000) * (204833815245021128514800608870400000000000000 : Int) = (-85545157686574368405775859505431914467053459 : Int) * 204833815245021128514800608870400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo))))) = N3.frac (-85545157686574368405775859505431914467053459) (204833815245021128514800608870400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (12802113452813820532175038054400 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-187303029857012383663162639266903 : Int) * 409667630490042257029601217740800 - (-70296539077312382611379676076791 : Int) * 409667630490042257029601217740800) * (12802113452813820532175038054400 : Int) = (-3656452836865625032868217599691 : Int) * 409667630490042257029601217740800 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))) = N3.frac (-3656452836865625032868217599691) (12802113452813820532175038054400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (81933526098008451405920243548160 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (409667630490042257029601217740800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-37460605971294924803987357774157 : Int) * 409667630490042257029601217740800 - (-70296539081650078082560406472909 : Int) * 81933526098008451405920243548160) * (102416907622510564257400304435200 : Int) = (-29251622693706136484344095599469 : Int) * 81933526098008451405920243548160 * 409667630490042257029601217740800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))) = N3.frac (-29251622693706136484344095599469) (102416907622510564257400304435200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-120181561098471657459828199950021 : Int) * 102416907622510564257400304435200 - (-47369026243990423360311342495141 : Int) * 204833815245021128514800608870400) * (204833815245021128514800608870400 : Int) = (-25443508610490810739205514959739 : Int) * 204833815245021128514800608870400 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi))) = N3.frac (-25443508610490810739205514959739) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-60090780504274020848702412375981 : Int) * 204833815245021128514800608870400 - (-94738052488249726542235610188341 : Int) * 102416907622510564257400304435200) * (204833815245021128514800608870400 : Int) = (-25443508520298315155169214563621 : Int) * 102416907622510564257400304435200 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo))) = N3.frac (-25443508520298315155169214563621) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (12802113452813820532175038054400 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (40966763049004225702960121774080 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-3656452836865625032868217599691 : Int) * 204833815245021128514800608870400 + (-25443508610490810739205514959739 : Int) * 12802113452813820532175038054400) * (40966763049004225702960121774080 : Int) = (-16789350800068162253019399310959 : Int) * 12802113452813820532175038054400 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi)))) = N3.frac (-16789350800068162253019399310959) (40966763049004225702960121774080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-29251622693706136484344095599469 : Int) * 204833815245021128514800608870400 + (-25443508520298315155169214563621 : Int) * 102416907622510564257400304435200) * (204833815245021128514800608870400 : Int) = (-83946753907710588123857405762559 : Int) * 102416907622510564257400304435200 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo)))) = N3.frac (-83946753907710588123857405762559) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (610452339783373858078720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-2374959892471800000 : Int) * (157148464642155793327314923 : Int) * (610452339783373858078720000000000000000 : Int) = (-1866106503443213935929916367349477483357 : Int) * 1862952697092815729 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G006082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-1866106503443213935929916367349477483357) (610452339783373858078720000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (1862952697092815729 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (4883618718266990864629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-2374959892471800000 : Int) * (1257187716482548928405104471 : Int) * (4883618718266990864629760000000000000000 : Int) = (-14928852019771310937630846155582027107089 : Int) * 1862952697092815729 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G006082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-14928852019771310937630846155582027107089) (4883618718266990864629760000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (102416907622510564257400304435200 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-172520516818212291445889191563099 : Int) * 102416907622510564257400304435200 - (-60090780504274020848702412375981 : Int) * 204833815245021128514800608870400) * (204833815245021128514800608870400 : Int) = (-52338955809664249748484366811137 : Int) * 204833815245021128514800608870400 * 102416907622510564257400304435200 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi))) = N3.frac (-52338955809664249748484366811137) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (2560422690562764106435007610880 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-2156506460224292645303453329563 : Int) * 204833815245021128514800608870400 - (-120181561098471657459828199950021 : Int) * 2560422690562764106435007610880) * (204833815245021128514800608870400 : Int) = (-52338955719471754164448066415019 : Int) * 2560422690562764106435007610880 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo))) = N3.frac (-52338955719471754164448066415019) (204833815245021128514800608870400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (610452339783373858078720000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (1250206391876349661345218560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-1866106503443213935929916367349477483357 : Int) * 204833815245021128514800608870400 + (-52338955809664249748484366811137 : Int) * 610452339783373858078720000000000000000) * (1250206391876349661345218560000000000000000 : Int) = (-4141237753632172415128245373231735989430761 : Int) * 610452339783373858078720000000000000000 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)))) = N3.frac (-4141237753632172415128245373231735989430761) (1250206391876349661345218560000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (4883618718266990864629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (1250206391876349661345218560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-14928852019771310937630846155582027107089 : Int) * 204833815245021128514800608870400 + (-52338955719471754164448066415019 : Int) * 4883618718266990864629760000000000000000) * (1250206391876349661345218560000000000000000 : Int) = (-4141237751091434568322364208694105140586659 : Int) * 4883618718266990864629760000000000000000 * 204833815245021128514800608870400 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)))) = N3.frac (-4141237751091434568322364208694105140586659) (1250206391876349661345218560000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (1250206391876349661345218560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (1250206391876349661345218560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-4141237753632172415128245373231735989430761 : Int) * 1 + (0 : Int) * 1250206391876349661345218560000000000000000) * (1250206391876349661345218560000000000000000 : Int) = (-4141237753632172415128245373231735989430761 : Int) * 1250206391876349661345218560000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)))) + (0 : Rat)) = N3.frac (-4141237753632172415128245373231735989430761) (1250206391876349661345218560000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (1250206391876349661345218560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (1250206391876349661345218560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-4141237751091434568322364208694105140586659 : Int) * 1 + (0 : Int) * 1250206391876349661345218560000000000000000) * (1250206391876349661345218560000000000000000 : Int) = (-4141237751091434568322364208694105140586659 : Int) * 1250206391876349661345218560000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)))) + (0 : Rat)) = N3.frac (-4141237751091434568322364208694105140586659) (1250206391876349661345218560000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (40966763049004225702960121774080 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (1250206391876349661345218560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (9767237436533981729259520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-16789350800068162253019399310959 : Int) * 1250206391876349661345218560000000000000000 - (-4141237751091434568322364208694105140586659 : Int) * 40966763049004225702960121774080) * (9767237436533981729259520000000000000000 : Int) = (28350526768611899776880224008447989761053 : Int) * 40966763049004225702960121774080 * 1250206391876349661345218560000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)))) + (0 : Rat))) = N3.frac (28350526768611899776880224008447989761053) (9767237436533981729259520000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (204833815245021128514800608870400 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (1250206391876349661345218560000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (625103195938174830672609280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-83946753907710588123857405762559 : Int) * 1250206391876349661345218560000000000000000 - (-4141237753632172415128245373231735989430761 : Int) * 204833815245021128514800608870400) * (625103195938174830672609280000000000000000 : Int) = (1814433714744215516268171130943996046473193 : Int) * 204833815245021128514800608870400 * 1250206391876349661345218560000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)))) + (0 : Rat))) = N3.frac (1814433714744215516268171130943996046473193) (625103195938174830672609280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-2341142621193925588897054702258079877046551 : Int) * (12802113452813820532175038054400000000000000 : Int) = (-2341142621193925588897054702258079877046551 : Int) * 1 * 25604226905627641064350076108800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi)))))) = N3.frac (-2341142621193925588897054702258079877046551) (12802113452813820532175038054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (25604226905627641064350076108800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-2341142546304825373557038850895130357415863 : Int) * (12802113452813820532175038054400000000000000 : Int) = (-2341142546304825373557038850895130357415863 : Int) * 1 * 25604226905627641064350076108800000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo)))))) = N3.frac (-2341142546304825373557038850895130357415863) (12802113452813820532175038054400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (9767237436533981729259520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (320052836320345513304375951360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((28350526768611899776880224008447989761053 : Int) * 12802113452813820532175038054400000000000000 - (-2341142546304825373557038850895130357415863 : Int) * 9767237436533981729259520000000000000000) * (320052836320345513304375951360000000000000000 : Int) = (987518624811495366227737151581201987425581279 : Int) * 9767237436533981729259520000000000000000 * 12802113452813820532175038054400000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))))))) = N3.frac (987518624811495366227737151581201987425581279) (320052836320345513304375951360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (625103195938174830672609280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (12802113452813820532175038054400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (320052836320345513304375951360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((1814433714744215516268171130943996046473193 : Int) * 12802113452813820532175038054400000000000000 - (-2341142621193925588897054702258079877046551 : Int) * 625103195938174830672609280000000000000000) * (320052836320345513304375951360000000000000000 : Int) = (987518627478886484051729986599777972720438591 : Int) * 625103195938174830672609280000000000000000 * 12802113452813820532175038054400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))))))) = N3.frac (987518627478886484051729986599777972720438591) (320052836320345513304375951360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (320052836320345513304375951360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((987518624811495366227737151581201987425581279 : Int) * 204833815245021128514800608870400000000000000 - (-85545157686574368405775859505431914467053459 : Int) * 320052836320345513304375951360000000000000000) * (5120845381125528212870015221760000000000000000 : Int) = (17938926939148285069788190912935029660485636939 : Int) * 320052836320345513304375951360000000000000000 * 204833815245021128514800608870400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)))))) = N3.frac (17938926939148285069788190912935029660485636939) (5120845381125528212870015221760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (320052836320345513304375951360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (204833815245021128514800608870400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((987518627478886484051729986599777972720438591 : Int) * 204833815245021128514800608870400000000000000 - (-85545157687162952462525215938474300387053459 : Int) * 320052836320345513304375951360000000000000000) * (5120845381125528212870015221760000000000000000 : Int) = (17938926981841257556390810184058305073203353931 : Int) * 320052836320345513304375951360000000000000000 * 204833815245021128514800608870400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)))))) = N3.frac (17938926981841257556390810184058305073203353931) (5120845381125528212870015221760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (320560921321 : Int) * (549755813888 : Int) = (320560921321 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G006082FS48.d.lo) = N3.frac (320560921321) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (80140230543 : Int) * (137438953472 : Int) = (80140230543 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G006082FS48.d.hi) = N3.frac (80140230543) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((17938926939148285069788190912935029660485636939 : Int) * 137438953472 - (80140230543 : Int) * 5120845381125528212870015221760000000000000000) * (5120845381125528212870015221760000000000000000 : Int) = (14952977766433847101966658695995029660485636939 : Int) * 5120845381125528212870015221760000000000000000 * 137438953472 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G006082FS48.d.hi)) = N3.frac (14952977766433847101966658695995029660485636939) (5120845381125528212870015221760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((17938926981841257556390810184058305073203353931 : Int) * 549755813888 - (320560921321 : Int) * 5120845381125528212870015221760000000000000000) * (5120845381125528212870015221760000000000000000 : Int) = (14952977817053683314699208894013305073203353931 : Int) * 5120845381125528212870015221760000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G006082FS48.d.lo)) = N3.frac (14952977817053683314699208894013305073203353931) (5120845381125528212870015221760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G006082D.lo = N3.frac (14952977766433847101966658695995029660485636939) (5120845381125528212870015221760000000000000000) := by simp only [q11EdgeS005G006082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G006082D.hi = N3.frac (14952977817053683314699208894013305073203353931) (5120845381125528212870015221760000000000000000) := by simp only [q11EdgeS005G006082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (14952977766433847101966658695995029660485636939 : Int) * 5120845381125528212870015221760000000000000000 = (14952977766433847101966658695995029660485636939 : Int) * 5120845381125528212870015221760000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.hi)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G006082FS48.d.hi)) = q11EdgeS005G006082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (5120845381125528212870015221760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (14952977817053683314699208894013305073203353931 : Int) * 5120845381125528212870015221760000000000000000 = (14952977817053683314699208894013305073203353931 : Int) * 5120845381125528212870015221760000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E2.l.hi) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E2.a.lo)))) - (((q11EdgeS005G006082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * q11EdgeS005G006082E0.l.lo) + (q11EdgeS005G006082Yp * q11EdgeS005G006082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 0 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 5 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 6 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 7 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082PE.getD 8 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 0 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 1 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 2 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 4 dflt).l.hi) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G006082Xp * (q11EdgeS005G006082FE.getD 3 dflt).l.lo) + (q11EdgeS005G006082Yp * (q11EdgeS005G006082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G006082FS48.d.lo)) = q11EdgeS005G006082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G006082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G006082C q11LiteralS005G006082S = q11EdgeS005G006082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G006082C q11LiteralS005G006082S q11EdgeS005G006082X q11EdgeS005G006082Y q11EdgeS005G006082PE q11EdgeS005G006082FE q11EdgeS005G006082E0 q11EdgeS005G006082E2 q11LiteralS005G006082FS48 q11EdgeS005G006082W
    q11EdgeS005G006082X_exact q11EdgeS005G006082Y_exact q11EdgeS005G006082PE_exact q11EdgeS005G006082FE_exact q11EdgeS005G006082E0_exact q11EdgeS005G006082E2_exact q11LiteralS005G006082FS48_exact q11EdgeS005G006082WCore_exact
theorem q11EdgeS005G006082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G006082C q11LiteralS005G006082S = (q11EdgeS005G006082W, q11EdgeS005G006082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G006082C q11LiteralS005G006082S q11EdgeS005G006082X q11EdgeS005G006082Y q11EdgeS005G006082Xp q11EdgeS005G006082Yp q11EdgeS005G006082PE q11EdgeS005G006082FE q11EdgeS005G006082E0 q11EdgeS005G006082E2 q11LiteralS005G006082FS48 q11EdgeS005G006082W q11EdgeS005G006082D
    q11EdgeS005G006082X_exact q11EdgeS005G006082Y_exact q11EdgeS005G006082Xp_exact q11EdgeS005G006082Yp_exact q11EdgeS005G006082PE_exact q11EdgeS005G006082FE_exact q11EdgeS005G006082E0_exact q11EdgeS005G006082E2_exact q11LiteralS005G006082FS48_exact q11EdgeS005G006082WCore_exact q11EdgeS005G006082DCore_exact
def q11EdgeS005G006082TAtanMagnitude : Rat := ((928952473 : Rat) / 1000000000)
def q11EdgeS005G006082TAtanReduced : Rat := ((928952473 : Rat) / 1000000000)
def q11EdgeS005G006082TAtanRatio : Rat := ((715809892 : Rat) / 6786857419)
def q11EdgeS005G006082TAtanDown : Rat := ((14495687233 : Rat) / 137438953472)
def q11EdgeS005G006082TAtanUp : Rat := ((115965497865 : Rat) / 1099511627776)
def q11EdgeS005G006082TAtanIndex : Nat := 3
theorem q11EdgeS005G006082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G006082T = q11EdgeS005G006082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G006082T = N3.frac (928952473) (1000000000) := by simp only [q11LiteralS005G006082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (928952473 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G006082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G006082TAtanMagnitude = N3.frac (928952473) (1000000000) := by simp only [q11EdgeS005G006082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (928952473 : Int) * 1000000000 = (928952473 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G006082T = q11EdgeS005G006082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G006082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G006082TAtanMagnitude = q11EdgeS005G006082TAtanReduced := by
  have hBridge1 : q11EdgeS005G006082TAtanMagnitude = N3.frac (928952473) (1000000000) := by simp only [q11EdgeS005G006082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G006082TAtanReduced = N3.frac (928952473) (1000000000) := by simp only [q11EdgeS005G006082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : (928952473 : Int) * 1 ≤ (1 : Int) * 1000000000 := by decide +kernel
  have hBridge7 : q11EdgeS005G006082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS005G006082TAtanMagnitude) = q11EdgeS005G006082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS005G006082TAtanMagnitude) = N3.frac (928952473) (1000000000) := hBridge8.trans hBridge1
  have hInt10 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (928952473 : Int) * 1000000000 = (928952473 : Int) * 1000000000 := by decide +kernel
  have hBridge13 : (q11AtanPArg082 q11EdgeS005G006082TAtanMagnitude) = q11EdgeS005G006082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G006082TAtanIndex_exact : atIdx q11EdgeS005G006082TAtanReduced = q11EdgeS005G006082TAtanIndex := by
  have hBridge1 : q11EdgeS005G006082TAtanReduced = N3.frac (928952473) (1000000000) := by simp only [q11EdgeS005G006082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1000000000 ≤ (928952473 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 1000000000 ≤ (928952473 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1000000000 ≤ (928952473 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G006082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G006082TAtanIndex]
theorem q11EdgeS005G006082TAtanRatio_exact : (q11EdgeS005G006082TAtanReduced - (q11EdgeS005G006082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G006082TAtanReduced * ((q11EdgeS005G006082TAtanIndex : Rat) / 4)) = q11EdgeS005G006082TAtanRatio := by
  have hBridge1 : q11EdgeS005G006082TAtanReduced = N3.frac (928952473) (1000000000) := by simp only [q11EdgeS005G006082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G006082TAtanRatio = N3.frac (715809892) (6786857419) := by simp only [q11EdgeS005G006082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G006082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G006082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G006082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G006082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((928952473 : Int) * 4 - (3 : Int) * 1000000000) * (1000000000 : Int) = (178952473 : Int) * 1000000000 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G006082TAtanReduced - ((q11EdgeS005G006082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (178952473) (1000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (928952473 : Int) * (3 : Int) * (4000000000 : Int) = (2786857419 : Int) * 1000000000 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G006082TAtanReduced * ((q11EdgeS005G006082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (2786857419) (4000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4000000000 + (2786857419 : Int) * 1) * (4000000000 : Int) = (6786857419 : Int) * 1 * 4000000000 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G006082TAtanReduced * ((q11EdgeS005G006082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (6786857419) (4000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6786857419 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (6786857419 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (178952473 : Int) * 4000000000 * (6786857419 : Int) = (715809892 : Int) * 1000000000 * (6786857419 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G006082TAtanReduced - ((q11EdgeS005G006082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082TAtanReduced * ((q11EdgeS005G006082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (715809892) (6786857419) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (6786857419 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6786857419 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (715809892 : Int) * 6786857419 = (715809892 : Int) * 6786857419 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G006082TAtanReduced - ((q11EdgeS005G006082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G006082TAtanReduced * ((q11EdgeS005G006082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G006082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G006082TAtanDown_exact : rdn q11EdgeS005G006082TAtanRatio = q11EdgeS005G006082TAtanDown := by
  have hBridge1 : q11EdgeS005G006082TAtanRatio = N3.frac (715809892) (6786857419) := by simp only [q11EdgeS005G006082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (6786857419 : Nat) := by decide +kernel
  have hInt3 : (115965497864 : Int) * 6786857419 ≤ (715809892 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (715809892 : Int) * 1099511627776 < ((115965497864 : Int)+1) * 6786857419 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G006082TAtanRatio * (1099511627776 : Rat)⌋ = (115965497864 : Int) := N3.floor_mul (115965497864 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G006082TAtanRatio) = N3.frac (115965497864) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (115965497864 : Int) * 137438953472 = (14495687233 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G006082TAtanRatio) = q11EdgeS005G006082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G006082TAtanUp_exact : rup q11EdgeS005G006082TAtanRatio = q11EdgeS005G006082TAtanUp := by
  have hBridge1 : q11EdgeS005G006082TAtanRatio = N3.frac (715809892) (6786857419) := by simp only [q11EdgeS005G006082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G006082TAtanRatio) = N3.frac (-715809892) (6786857419) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (715809892) (6786857419))
  have hInt3 : 0 < (6786857419 : Nat) := by decide +kernel
  have hInt4 : (-115965497865 : Int) * 6786857419 ≤ (-715809892 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-715809892 : Int) * 1099511627776 < ((-115965497865 : Int)+1) * 6786857419 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G006082TAtanRatio) * (1099511627776 : Rat)⌋ = (-115965497865 : Int) := N3.floor_mul (-115965497865 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G006082TAtanRatio) = N3.frac (115965497865) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G006082TAtanUp = N3.frac (115965497865) (1099511627776) := by simp only [q11EdgeS005G006082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (115965497865 : Int) * 1099511627776 = (115965497865 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G006082TAtanRatio) = q11EdgeS005G006082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G006082TAtanH0 : Rat := ((8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G006082TAtanH1 : Rat := ((146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G006082TAtanH2 : Rat := ((4634016266184384560421558899533404895477856144119868819643786147516997 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G006082TAtanH3 : Rat := ((35021537601482223262085974045281641878775748415 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G006082TAtanH4 : Rat := ((205893000711051756636023 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G006082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G006082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G006082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G006082TAtanP1 : Rat := ((210124948356959196289 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G006082TAtanP2 : Rat := ((44152493922014769244115703759288831371521 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G006082TAtanP3 : Rat := ((9277540505194308187209161031371307865360975970500185723485569 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G006082TAtanP4 : Rat := ((1949442719533551140006102507124077105597246448184639264432135634056052701929853441 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G006082TAtanP5 : Rat := ((409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G006082TAtanP6 : Rat := ((86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G006082TAtanH6_exact : hsum (-q11EdgeS005G006082TAtanDown ^ 2) 6 0 = q11EdgeS005G006082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G006082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G006082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G006082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G006082TAtanH5_exact : hsum (-q11EdgeS005G006082TAtanDown ^ 2) 5 1 = q11EdgeS005G006082TAtanH5 := by
  have hBridge1 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (-210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G006082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-210124948356959196289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH6)) = q11EdgeS005G006082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G006082TAtanDown ^ 2) 5 0 q11EdgeS005G006082TAtanH6 q11EdgeS005G006082TAtanH5
    q11EdgeS005G006082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_1911927f461a9528 : q11EdgeS005G006082TAtanH4 = N3.frac (205893000711051756636023) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanH4_exact : hsum (-q11EdgeS005G006082TAtanDown ^ 2) 4 2 = q11EdgeS005G006082TAtanH4 := by
  have hBridge1 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (-210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G006082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-210124948356959196289 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-210124948356959196289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH5) = N3.frac (-210124948356959196289) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-210124948356959196289 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (205893000711051756636023 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH5)) = N3.frac (205893000711051756636023) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082TAtanH4 = N3.frac (205893000711051756636023) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1911927f461a9528
  have hInt23 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (205893000711051756636023 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (205893000711051756636023 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH5)) = q11EdgeS005G006082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G006082TAtanDown ^ 2) 4 1 q11EdgeS005G006082TAtanH5 q11EdgeS005G006082TAtanH4
    q11EdgeS005G006082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_917017f0c9b0f6f2 : q11EdgeS005G006082TAtanH3 = N3.frac (35021537601482223262085974045281641878775748415) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanH3_exact : hsum (-q11EdgeS005G006082TAtanDown ^ 2) 3 3 = q11EdgeS005G006082TAtanH3 := by
  have hBridge1 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (-210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082TAtanH4 = N3.frac (205893000711051756636023) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_1911927f461a9528
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-210124948356959196289 : Int) * (205893000711051756636023 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-43263256141469113443800528370480392385318647 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH4) = N3.frac (-43263256141469113443800528370480392385318647) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-43263256141469113443800528370480392385318647 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35021537601482223262085974045281641878775748415 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH4)) = N3.frac (35021537601482223262085974045281641878775748415) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082TAtanH3 = N3.frac (35021537601482223262085974045281641878775748415) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_917017f0c9b0f6f2
  have hInt23 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (35021537601482223262085974045281641878775748415 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35021537601482223262085974045281641878775748415 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH4)) = q11EdgeS005G006082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G006082TAtanDown ^ 2) 3 2 q11EdgeS005G006082TAtanH4 q11EdgeS005G006082TAtanH3
    q11EdgeS005G006082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_16320f12a38d37c9 : q11EdgeS005G006082TAtanH2 = N3.frac (4634016266184384560421558899533404895477856144119868819643786147516997) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanH2_exact : hsum (-q11EdgeS005G006082TAtanDown ^ 2) 2 4 = q11EdgeS005G006082TAtanH2 := by
  have hBridge1 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (-210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082TAtanH3 = N3.frac (35021537601482223262085974045281641878775748415) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_917017f0c9b0f6f2
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-210124948356959196289 : Int) * (35021537601482223262085974045281641878775748415 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-7358898779892756800900292858549223745955825417057072541482865631935 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH3) = N3.frac (-7358898779892756800900292858549223745955825417057072541482865631935) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-7358898779892756800900292858549223745955825417057072541482865631935 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4634016266184384560421558899533404895477856144119868819643786147516997 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH3)) = N3.frac (4634016266184384560421558899533404895477856144119868819643786147516997) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082TAtanH2 = N3.frac (4634016266184384560421558899533404895477856144119868819643786147516997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_16320f12a38d37c9
  have hInt23 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (4634016266184384560421558899533404895477856144119868819643786147516997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4634016266184384560421558899533404895477856144119868819643786147516997 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH3)) = q11EdgeS005G006082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G006082TAtanDown ^ 2) 2 3 q11EdgeS005G006082TAtanH3 q11EdgeS005G006082TAtanH2
    q11EdgeS005G006082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_aac2c4944e7585e8 : q11EdgeS005G006082TAtanH1 = N3.frac (146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanH1_exact : hsum (-q11EdgeS005G006082TAtanDown ^ 2) 1 5 = q11EdgeS005G006082TAtanH1 := by
  have hBridge1 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (-210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082TAtanH2 = N3.frac (4634016266184384560421558899533404895477856144119868819643786147516997) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_16320f12a38d37c9
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-210124948356959196289 : Int) * (4634016266184384560421558899533404895477856144119868819643786147516997 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-973722428617302686137913523213574151731149466032061521296260869906286322231814842086824133 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH2) = N3.frac (-973722428617302686137913523213574151731149466032061521296260869906286322231814842086824133) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-973722428617302686137913523213574151731149466032061521296260869906286322231814842086824133 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH2)) = N3.frac (146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082TAtanH1 = N3.frac (146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aac2c4944e7585e8
  have hInt23 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH2)) = q11EdgeS005G006082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G006082TAtanDown ^ 2) 1 4 q11EdgeS005G006082TAtanH2 q11EdgeS005G006082TAtanH1
    q11EdgeS005G006082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_52707152e0c11401 : q11EdgeS005G006082TAtanH0 = N3.frac (8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanH0_exact : hsum (-q11EdgeS005G006082TAtanDown ^ 2) 0 6 = q11EdgeS005G006082TAtanH0 := by
  have hBridge1 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (-210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G006082TAtanH1 = N3.frac (146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_aac2c4944e7585e8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-210124948356959196289 : Int) * (146074812113028411666365509608838411849171725201727711571500127817863113754434053635527173947 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-30693962351502612653850949709798735153890658865634838222472752956503731032693728752796119473990428304940619882683 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH1) = N3.frac (-30693962351502612653850949709798735153890658865634838222472752956503731032693728752796119473990428304940619882683) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-30693962351502612653850949709798735153890658865634838222472752956503731032693728752796119473990428304940619882683 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH1)) = N3.frac (8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G006082TAtanH0 = N3.frac (8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_52707152e0c11401
  have hInt23 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G006082TAtanDown ^ 2)) * q11EdgeS005G006082TAtanH1)) = q11EdgeS005G006082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G006082TAtanDown ^ 2) 0 5 q11EdgeS005G006082TAtanH1 q11EdgeS005G006082TAtanH0
    q11EdgeS005G006082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G006082TAtanP0_exact : (q11EdgeS005G006082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G006082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G006082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G006082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_225e9b665092de23 : q11EdgeS005G006082TAtanP1 = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanP1_exact : (q11EdgeS005G006082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G006082TAtanP1 := by
  have hBridge1 : q11EdgeS005G006082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G006082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge9 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (210124948356959196289 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G006082TAtanP0 * (q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G006082TAtanP1 = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_225e9b665092de23
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210124948356959196289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (210124948356959196289 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082TAtanP0 * (q11EdgeS005G006082TAtanDown ^ 2)) = q11EdgeS005G006082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082TAtanDown ^ 2) 0 q11EdgeS005G006082TAtanP0 q11EdgeS005G006082TAtanP1 q11EdgeS005G006082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_25e4a3b0eb7a4111 : q11EdgeS005G006082TAtanP2 = N3.frac (44152493922014769244115703759288831371521) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanP2_exact : (q11EdgeS005G006082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G006082TAtanP2 := by
  have hBridge1 : q11EdgeS005G006082TAtanP1 = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_225e9b665092de23
  have hBridge2 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge9 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (210124948356959196289 : Int) * (210124948356959196289 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (44152493922014769244115703759288831371521 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G006082TAtanP1 * (q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (44152493922014769244115703759288831371521) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G006082TAtanP2 = N3.frac (44152493922014769244115703759288831371521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_25e4a3b0eb7a4111
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44152493922014769244115703759288831371521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (44152493922014769244115703759288831371521 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082TAtanP1 * (q11EdgeS005G006082TAtanDown ^ 2)) = q11EdgeS005G006082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082TAtanDown ^ 2) 1 q11EdgeS005G006082TAtanP1 q11EdgeS005G006082TAtanP2 q11EdgeS005G006082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_ece6eb36b1b1ad08 : q11EdgeS005G006082TAtanP3 = N3.frac (9277540505194308187209161031371307865360975970500185723485569) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanP3_exact : (q11EdgeS005G006082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G006082TAtanP3 := by
  have hBridge1 : q11EdgeS005G006082TAtanP2 = N3.frac (44152493922014769244115703759288831371521) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_25e4a3b0eb7a4111
  have hBridge2 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge9 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (44152493922014769244115703759288831371521 : Int) * (210124948356959196289 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (9277540505194308187209161031371307865360975970500185723485569 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G006082TAtanP2 * (q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (9277540505194308187209161031371307865360975970500185723485569) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G006082TAtanP3 = N3.frac (9277540505194308187209161031371307865360975970500185723485569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ece6eb36b1b1ad08
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9277540505194308187209161031371307865360975970500185723485569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (9277540505194308187209161031371307865360975970500185723485569 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082TAtanP2 * (q11EdgeS005G006082TAtanDown ^ 2)) = q11EdgeS005G006082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082TAtanDown ^ 2) 2 q11EdgeS005G006082TAtanP2 q11EdgeS005G006082TAtanP3 q11EdgeS005G006082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_6b899a4cd18e3d54 : q11EdgeS005G006082TAtanP4 = N3.frac (1949442719533551140006102507124077105597246448184639264432135634056052701929853441) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanP4_exact : (q11EdgeS005G006082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G006082TAtanP4 := by
  have hBridge1 : q11EdgeS005G006082TAtanP3 = N3.frac (9277540505194308187209161031371307865360975970500185723485569) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ece6eb36b1b1ad08
  have hBridge2 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge9 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (9277540505194308187209161031371307865360975970500185723485569 : Int) * (210124948356959196289 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1949442719533551140006102507124077105597246448184639264432135634056052701929853441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G006082TAtanP3 * (q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (1949442719533551140006102507124077105597246448184639264432135634056052701929853441) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G006082TAtanP4 = N3.frac (1949442719533551140006102507124077105597246448184639264432135634056052701929853441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6b899a4cd18e3d54
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1949442719533551140006102507124077105597246448184639264432135634056052701929853441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1949442719533551140006102507124077105597246448184639264432135634056052701929853441 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082TAtanP3 * (q11EdgeS005G006082TAtanDown ^ 2)) = q11EdgeS005G006082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082TAtanDown ^ 2) 3 q11EdgeS005G006082TAtanP3 q11EdgeS005G006082TAtanP4 q11EdgeS005G006082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb86ed53b0c9f1a2 : q11EdgeS005G006082TAtanP5 = N3.frac (409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanP5_exact : (q11EdgeS005G006082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G006082TAtanP5 := by
  have hBridge1 : q11EdgeS005G006082TAtanP4 = N3.frac (1949442719533551140006102507124077105597246448184639264432135634056052701929853441) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_6b899a4cd18e3d54
  have hBridge2 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge9 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1949442719533551140006102507124077105597246448184639264432135634056052701929853441 : Int) * (210124948356959196289 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G006082TAtanP4 * (q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G006082TAtanP5 = N3.frac (409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cb86ed53b0c9f1a2
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082TAtanP4 * (q11EdgeS005G006082TAtanDown ^ 2)) = q11EdgeS005G006082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082TAtanDown ^ 2) 4 q11EdgeS005G006082TAtanP4 q11EdgeS005G006082TAtanP5 q11EdgeS005G006082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_adf15b77ac2efe48 : q11EdgeS005G006082TAtanP6 = N3.frac (86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanP6_exact : (q11EdgeS005G006082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G006082TAtanP6 := by
  have hBridge1 : q11EdgeS005G006082TAtanP5 = N3.frac (409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_cb86ed53b0c9f1a2
  have hBridge2 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (14495687233 : Int) * (14495687233 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (210124948356959196289 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge7 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G006082TAtanDown ^ 2) = (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanDown) := pow_two q11EdgeS005G006082TAtanDown
  have hBridge9 : (q11EdgeS005G006082TAtanDown ^ 2) = N3.frac (210124948356959196289) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (409626550766837523925261864898774396859970379282840495313009464542062382994755943594453431554921080449 : Int) * (210124948356959196289 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G006082TAtanP5 * (q11EdgeS005G006082TAtanDown ^ 2)) = N3.frac (86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G006082TAtanP6 = N3.frac (86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_adf15b77ac2efe48
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G006082TAtanP5 * (q11EdgeS005G006082TAtanDown ^ 2)) = q11EdgeS005G006082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G006082TAtanDown ^ 2) 5 q11EdgeS005G006082TAtanP5 q11EdgeS005G006082TAtanP6 q11EdgeS005G006082TAtanP5_exact hBridge19
def q11EdgeS005G006082TAtanSeries : QI := ⟨((29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527 : Rat) / (45045 * 2 ^ 481)), ((29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G006082TAtanShifted : QI := ⟨((20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G006082TAtanPositive : QI := ⟨((20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Rat) / (4295825958251953125 * 2 ^ 481)), ((20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G006082TAtanValue : QI := ⟨((205768824939 : Rat) / 274877906944), ((411537649879 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0c8691536327e91b : q11EdgeS005G006082TAtanSeries.lo = N3.frac (29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_daab2b8eebf8ac4a : q11EdgeS005G006082TAtanSeries.hi = N3.frac (29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G006082TAtanSeries_exact : atser q11EdgeS005G006082TAtanRatio = q11EdgeS005G006082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G006082TAtanRatio q11EdgeS005G006082TAtanDown q11EdgeS005G006082TAtanUp q11EdgeS005G006082TAtanH0 q11EdgeS005G006082TAtanP6 q11EdgeS005G006082TAtanSeries
    q11EdgeS005G006082TAtanDown_exact q11EdgeS005G006082TAtanUp_exact q11EdgeS005G006082TAtanH0_exact q11EdgeS005G006082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G006082TAtanSeries.lo = N3.frac (29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c8691536327e91b
      have hBridge3 : q11EdgeS005G006082TAtanSeries.hi = N3.frac (29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_daab2b8eebf8ac4a
      have hBridge4 : q11EdgeS005G006082TAtanDown = N3.frac (14495687233) (137438953472) := by simp only [q11EdgeS005G006082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G006082TAtanUp = N3.frac (115965497865) (1099511627776) := by simp only [q11EdgeS005G006082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G006082TAtanH0 = N3.frac (8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_52707152e0c11401
      have hBridge7 : q11EdgeS005G006082TAtanP6 = N3.frac (86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_adf15b77ac2efe48
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (137438953472 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 137438953472 ≤ (14495687233 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G006082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (14495687233 : Int) * (8302310888143301493214488524594255331899411133868909394226308780595219043517955366007362118634910493044849784561477 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (120347701945655746529659097436585953519756471613441603801520068103589914829961697005296761247103903422127964318470602652523141 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanH0) = N3.frac (120347701945655746529659097436585953519756471613441603801520068103589914829961697005296761247103903422127964318470602652523141) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (14495687233 : Int) * (86072757825521059179609984422846279202060448272612888235089596876323231988314008588783642921081265859532642091898551253761 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1247683776720506459122509905117581682950861067319571547540644172051235353914300579495483399690348532075506091318292242140339470933313 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanP6) = N3.frac (1247683776720506459122509905117581682950861067319571547540644172051235353914300579495483399690348532075506091318292242140339470933313) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (1247683776720506459122509905117581682950861067319571547540644172051235353914300579495483399690348532075506091318292242140339470933313 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1247683776720506459122509905117581682950861067319571547540644172051235353914300579495483399690348532075506091318292242140339470933313 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (1247683776720506459122509905117581682950861067319571547540644172051235353914300579495483399690348532075506091318292242140339470933313) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((120347701945655746529659097436585953519756471613441603801520068103589914829961697005296761247103903422127964318470602652523141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1247683776720506459122509905117581682950861067319571547540644172051235353914300579495483399690348532075506091318292242140339470933313 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanH0) - ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((120347701945655746529659097436585953519756471613441603801520068103589914829961697005296761247103903422127964318470602652523141 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1247683776720506459122509905117581682950861067319571547540644172051235353914300579495483399690348532075506091318292242140339470933313 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (29552949605848958891018853413989013524332096933309029523278433964162718901671045686394008477659548960054068248648309496663706892252198652470351164617 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanH0) + ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (29552949605848958891018853413989013524332096933309029523278433964162718901671045686394008477659548960054068248648309496663706892252198652470351164617) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((115965497865 : Int) * 137438953472 - (14495687233 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
      have hBridge46 : (q11EdgeS005G006082TAtanUp - q11EdgeS005G006082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((29552949605848958891018853413989013524332096933309029523278433964162718901671045686394008477659548960054068248648309496663706892252198652470351164617 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanH0) + ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G006082TAtanUp - q11EdgeS005G006082TAtanDown)) = N3.frac (29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanH0) - ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G006082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanH0) + ((q11EdgeS005G006082TAtanDown * q11EdgeS005G006082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G006082TAtanUp - q11EdgeS005G006082TAtanDown)) = q11EdgeS005G006082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_d917ee3d30536cfc : q11EdgeS005G006082TAtanShifted.lo = N3.frac (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_77a8a223f23c32a9 : q11EdgeS005G006082TAtanShifted.hi = N3.frac (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G006082TAtanShifted_exact : atanS q11EdgeS005G006082TAtanReduced = q11EdgeS005G006082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G006082TAtanReduced q11EdgeS005G006082TAtanRatio q11EdgeS005G006082TAtanIndex q11EdgeS005G006082TAtanSeries q11EdgeS005G006082TAtanShifted
    q11EdgeS005G006082TAtanIndex_exact q11EdgeS005G006082TAtanRatio_exact q11EdgeS005G006082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G006082TAtanShifted.lo = N3.frac (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d917ee3d30536cfc
      have hBridge3 : q11EdgeS005G006082TAtanShifted.hi = N3.frac (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77a8a223f23c32a9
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
      have hBridge22 : q11EdgeS005G006082TAtanSeries.lo = N3.frac (29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0c8691536327e91b
      have hBridge23 : q11EdgeS005G006082TAtanSeries.hi = N3.frac (29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_daab2b8eebf8ac4a
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (29552949605840312442446180304227294530689632092246180056081909333338262237558730625391382374643645260094214133321026239450871127014166099936783305527 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Int) * 500000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G006082TAtanSeries.lo) = N3.frac (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (29552949606104743659268037885745218922193934154011840266185935854985998011218638629621102301536332365361892309669282526239912048385136669113796064457 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G006082TAtanSeries.hi) = N3.frac (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G006082TAtanSeries.lo) = q11EdgeS005G006082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G006082TAtanSeries.hi) = q11EdgeS005G006082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G006082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_819fb7eb582f1b24 : q11EdgeS005G006082TAtanPositive.lo = N3.frac (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb4e2e6f7147814a : q11EdgeS005G006082TAtanPositive.hi = N3.frac (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G006082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G006082TAtanPositive_exact : atanP q11EdgeS005G006082TAtanMagnitude = q11EdgeS005G006082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G006082TAtanMagnitude q11EdgeS005G006082TAtanReduced q11EdgeS005G006082TAtanShifted q11EdgeS005G006082TAtanPositive q11EdgeS005G006082TAtanReduced_exact q11EdgeS005G006082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G006082TAtanMagnitude = N3.frac (928952473) (1000000000) := by simp only [q11EdgeS005G006082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082TAtanShifted.lo = N3.frac (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d917ee3d30536cfc
  have hBridge3 : q11EdgeS005G006082TAtanShifted.hi = N3.frac (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_77a8a223f23c32a9
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (928952473 : Int) * 1 ≤ (1 : Int) * 1000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G006082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G006082TAtanPositive.lo = N3.frac (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_819fb7eb582f1b24
  have hBridge10 : q11EdgeS005G006082TAtanPositive.hi = N3.frac (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb4e2e6f7147814a
  have hInt11 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS005G006082TAtanShifted.lo = q11EdgeS005G006082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt17 : (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS005G006082TAtanShifted.hi = q11EdgeS005G006082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS005G006082TAtanValue_exact : atanI q11LiteralS005G006082T = q11EdgeS005G006082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G006082T q11EdgeS005G006082TAtanMagnitude q11EdgeS005G006082TAtanPositive q11EdgeS005G006082TAtanValue q11EdgeS005G006082TAtanMagnitude_exact q11EdgeS005G006082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G006082T = N3.frac (928952473) (1000000000) := by simp only [q11LiteralS005G006082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G006082TAtanPositive.lo = N3.frac (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_819fb7eb582f1b24
  have hBridge3 : q11EdgeS005G006082TAtanPositive.hi = N3.frac (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fb4e2e6f7147814a
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (928952473 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G006082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (823075299756 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14074979700535009418451217296484730090496666819194778165986996918895387783190411440422744823669944251171783945689892665705861651508237484367974370298711803028307968 rfl
  have hInt11 : (20077717285142014490101115160244206009192682621224511075476707094199466316101558485727278954026697052252663504505883742343919859067125095358729742957301530960011143 : Int) * 1099511627776 < ((823075299756 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12745997214630676247172265830352652463070380936302892101204074638402294020538901906119458776735748009740997600399997114019299722483450445094809629701288196971692031 rfl
  have hBridge12 : (rdn q11EdgeS005G006082TAtanPositive.lo) = N3.frac (823075299756) 1099511627776 := root129_rdn_cert (823075299756 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((823075299758 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14981625575878913279137984951197677387448351873020807487927514710173847458957447671832881697523723396277991368982878340034572511774120889905439876316148508080996351 rfl
  have hInt15 : (20077717285167232616121841927633111737688229930737386304605441466178266424500073181345180724317354075681038419931493929728604395962466786550752416283693426409005177 : Int) * 1099511627776 ≤ (823075299758 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11839351339286772386485498175639705166118695882476862779263556847123834344771865674709321902881968864634790177107011439690588862217567039557344123683851491919003648 rfl
  have hBridge16 : (rup q11EdgeS005G006082TAtanPositive.hi) = N3.frac (823075299758) 1099511627776 := root129_rup_cert (823075299758 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G006082TAtanValue.lo = N3.frac (205768824939) (274877906944) := by simp only [q11EdgeS005G006082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G006082TAtanValue.hi = N3.frac (411537649879) (549755813888) := by simp only [q11EdgeS005G006082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (823075299756 : Int) * 274877906944 = (205768824939 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G006082TAtanPositive.lo) = q11EdgeS005G006082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (823075299758 : Int) * 549755813888 = (411537649879 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G006082TAtanPositive.hi) = q11EdgeS005G006082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G006082T : QI := ⟨((205768824939 : Rat) / 137438953472), ((411537649879 : Rat) / 274877906944)⟩
theorem q11EdgeS005G006082T_exact : smul 2 (atanI q11LiteralS005G006082T) = q11EdgeS005G006082T := by
  exact q11TFromAtan082_exact q11LiteralS005G006082T q11EdgeS005G006082TAtanValue q11EdgeS005G006082T q11EdgeS005G006082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G006082TAtanValue.lo = N3.frac (205768824939) (274877906944) := by simp only [q11EdgeS005G006082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G006082TAtanValue.hi = N3.frac (411537649879) (549755813888) := by simp only [q11EdgeS005G006082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G006082T.lo = N3.frac (205768824939) (137438953472) := by simp only [q11EdgeS005G006082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G006082T.hi = N3.frac (411537649879) (274877906944) := by simp only [q11EdgeS005G006082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (205768824939 : Int) * (137438953472 : Int) = (205768824939 : Int) * 1 * 274877906944 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G006082TAtanValue.lo) = N3.frac (205768824939) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (205768824939 : Int) * 137438953472 = (205768824939 : Int) * 137438953472 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G006082TAtanValue.lo) = q11EdgeS005G006082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (411537649879 : Int) * (274877906944 : Int) = (411537649879 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G006082TAtanValue.hi) = N3.frac (411537649879) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (411537649879 : Int) * 274877906944 = (411537649879 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G006082TAtanValue.hi) = q11EdgeS005G006082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
