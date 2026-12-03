/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G004.Edges08_08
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

def q11EdgeS005G004082PE : List EV := [q11EdgeS005G004082P00, q11EdgeS005G004082P01, q11EdgeS005G004082P02, q11EdgeS005G004082P03, q11EdgeS005G004082P04, q11EdgeS005G004082P05, q11EdgeS005G004082P06, q11EdgeS005G004082P07, q11EdgeS005G004082P08]
def q11EdgeS005G004082FE : List EV := [q11EdgeS005G004082F00, q11EdgeS005G004082F01, q11EdgeS005G004082F02, q11EdgeS005G004082F03, q11EdgeS005G004082F04]
theorem q11EdgeS005G004082PE_exact : q11PEdges q11EdgeS005G004082X q11EdgeS005G004082Y = q11EdgeS005G004082PE := by
  change [edge (q11EdgeS005G004082X - pinnedEdge 0) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X - pinnedEdge 1) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X - pinnedEdge 2) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X - pinnedEdge 3) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X - pinnedEdge 4) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X - pinnedEdge 5) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X - pinnedEdge 6) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X - pinnedEdge 7) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X - pinnedEdge 8) q11EdgeS005G004082Y] = q11EdgeS005G004082PE
  rw [q11EdgeS005G004082P00_exact, q11EdgeS005G004082P01_exact, q11EdgeS005G004082P02_exact, q11EdgeS005G004082P03_exact, q11EdgeS005G004082P04_exact, q11EdgeS005G004082P05_exact, q11EdgeS005G004082P06_exact, q11EdgeS005G004082P07_exact, q11EdgeS005G004082P08_exact]
  rfl
theorem q11EdgeS005G004082FE_exact : q11FEdges q11EdgeS005G004082X q11EdgeS005G004082Y = q11EdgeS005G004082FE := by
  change [edge (q11EdgeS005G004082X + frequencyEdge 0) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X + frequencyEdge 1) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X + frequencyEdge 2) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X + frequencyEdge 3) q11EdgeS005G004082Y, edge (q11EdgeS005G004082X + frequencyEdge 4) q11EdgeS005G004082Y] = q11EdgeS005G004082FE
  rw [q11EdgeS005G004082F00_exact, q11EdgeS005G004082F01_exact, q11EdgeS005G004082F02_exact, q11EdgeS005G004082F03_exact, q11EdgeS005G004082F04_exact]
  rfl
def q11EdgeS005G004082W : QI := ⟨((-186559520881448831907884111035722902666563025226793 : Rat) / 35819304114248618208133120000000000000000000000000), ((-1119357124750482481495032728976961730453580821959127 : Rat) / 214915824685491709248798720000000000000000000000000)⟩
def q11EdgeS005G004082D : QI := ⟨((205693056255328778749464721133556710940614133 : Rat) / 73357934825981170090256629760000000000000000), ((205693056639008982018040623918767693298949157 : Rat) / 73357934825981170090256629760000000000000000)⟩
theorem q11EdgeS005G004082WCore_exact : q11WIcore q11EdgeS005G004082X q11EdgeS005G004082PE q11EdgeS005G004082FE q11EdgeS005G004082E0 q11EdgeS005G004082E2 q11LiteralS005G004082FS48 = q11EdgeS005G004082W := by
  exact q11WICore082_exact q11EdgeS005G004082X q11EdgeS005G004082PE q11EdgeS005G004082FE q11EdgeS005G004082E0 q11EdgeS005G004082E2 q11LiteralS005G004082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G004082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G004082X = (Li2Lean.P0.Q11Data.N3.frac (718768366486428045409) (533749224457869205000)) := by unfold q11EdgeS005G004082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G004082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (297319035425) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (148659517715) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G004082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (119415285547) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (238830571099) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G004082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (187860720203) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (11741295013) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G004082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (72093446675) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (72093446677) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G004082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (53703654693) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (53703654695) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G004082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (76899930789) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (76899930805) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G004082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6473659941) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (51789279683) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G004082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30933056055) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (15466528031) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G004082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12941432417) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (12941432421) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G004082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (805137553709) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (402568776857) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G004082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (926554239393) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (231638559849) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G004082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1618755823245) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (3237511646497) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G004082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (610873409197) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (4886987273611) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G004082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (211025758381) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (6752824268201) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G004082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (109271368355) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (218542736717) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G004082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-123275827213) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-123275827209) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G004082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-89510822025) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-89510821943) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G004082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0034 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((297319035425 : Int) * (1099511627776) - (12941432421) * (1099511627776)) * (274877906944) = (71094400751) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (297319035425) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (12941432421) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (71094400751) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((148659517715 : Int) * (1099511627776) - (12941432417) * (549755813888)) * (1099511627776) = (284377603013) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (148659517715) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (12941432417) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (284377603013) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (71094400751) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (284377603013) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((109271368355 : Int) * (1099511627776) - (-123275827209) * (274877906944)) * (1099511627776) = (560361300629) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (109271368355) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-123275827209) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (560361300629) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((218542736717 : Int) * (1099511627776) - (-123275827213) * (549755813888)) * (1099511627776) = (560361300647) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (218542736717) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-123275827213) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (560361300647) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082E0.g q11EdgeS005G004082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (560361300629) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (560361300647) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((71094400751 : Int) * (1099511627776) + (560361300629) * (274877906944)) * (1099511627776) = (844738903633) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (71094400751) (274877906944)) + (Li2Lean.P0.Q11Data.N3.frac (560361300629) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (844738903633) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((284377603013 : Int) * (1099511627776) + (560361300647) * (1099511627776)) * (274877906944) = (211184725915) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (284377603013) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (560361300647) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (211184725915) (274877906944)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082E0.g q11EdgeS005G004082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (844738903633) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (211184725915) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (279838313392567329751040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((718768366486428045409 : Int) * (1257187716482548928405104471)) * (279838313392567329751040000000000000000000000000) = (903626761342964324425598254582266833566976923639) * (533749224457869205000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (718768366486428045409) (533749224457869205000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (903626761342964324425598254582266833566976923639) (279838313392567329751040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (533749224457869205000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (34979789174070916218880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((718768366486428045409 : Int) * (157148464642155793327314923)) * (34979789174070916218880000000000000000000000000) = (112953345226692514782217039544397380565087338507) * (533749224457869205000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (718768366486428045409) (533749224457869205000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (112953345226692514782217039544397380565087338507) (34979789174070916218880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (533749224457869205000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (533749224457869205000) ≤ (718768366486428045409) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (718768366486428045409) (533749224457869205000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (903626761342964324425598254582266833566976923639) (279838313392567329751040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (112953345226692514782217039544397380565087338507) (34979789174070916218880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((805137553709 : Int) * (549755813888) - (218542736717) * (1099511627776)) * (1099511627776) = (368052080275) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (805137553709) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (218542736717) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (368052080275) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((402568776857 : Int) * (274877906944) - (109271368355) * (549755813888)) * (549755813888) = (184026040147) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (402568776857) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (109271368355) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (184026040147) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (368052080275) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (184026040147) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (279838313392567329751040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (279838313392567329751040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((903626761342964324425598254582266833566976923639 : Int) * (1099511627776) + (368052080275) * (279838313392567329751040000000000000000000000000)) * (279838313392567329751040000000000000000000000000) = (997300234895137304731322604259829547190023798639) * (279838313392567329751040000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (903626761342964324425598254582266833566976923639) (279838313392567329751040000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (368052080275) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (997300234895137304731322604259829547190023798639) (279838313392567329751040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (34979789174070916218880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (34979789174070916218880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((112953345226692514782217039544397380565087338507 : Int) * (549755813888) + (184026040147) * (34979789174070916218880000000000000000000000000)) * (34979789174070916218880000000000000000000000000) = (124662529421318602045968662356549289439599057257) * (34979789174070916218880000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (112953345226692514782217039544397380565087338507) (34979789174070916218880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (184026040147) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (124662529421318602045968662356549289439599057257) (34979789174070916218880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (997300234895137304731322604259829547190023798639) (279838313392567329751040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (124662529421318602045968662356549289439599057257) (34979789174070916218880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (279838313392567329751040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (279838313392567329751040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((997300234895137304731322604259829547190023798639 : Int) * (2000000000000000000000) + (1693147180559945309417) * (279838313392567329751040000000000000000000000000)) * (279838313392567329751040000000000000000000000000) = (1234203960561775183885040607516155328378795638639) * (279838313392567329751040000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (997300234895137304731322604259829547190023798639) (279838313392567329751040000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1234203960561775183885040607516155328378795638639) (279838313392567329751040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (34979789174070916218880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (34979789174070916218880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((124662529421318602045968662356549289439599057257 : Int) * (1000000000000000000000) + (846573590279972654709) * (34979789174070916218880000000000000000000000000)) * (34979789174070916218880000000000000000000000000) = (154275495129648336940200902658177047546304977257) * (34979789174070916218880000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (124662529421318602045968662356549289439599057257) (34979789174070916218880000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (154275495129648336940200902658177047546304977257) (34979789174070916218880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1234203960561775183885040607516155328378795638639) (279838313392567329751040000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (154275495129648336940200902658177047546304977257) (34979789174070916218880000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0169 : ((297319035425 : Int) * (1099511627776) - (238830571099) * (1099511627776)) * (549755813888) = (29244232163) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (297319035425) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (238830571099) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (29244232163) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((148659517715 : Int) * (549755813888) - (119415285547) * (549755813888)) * (68719476736) = (3655529021) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (148659517715) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (119415285547) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (3655529021) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (29244232163) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (3655529021) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (29244232163)) * (51539607552000000000000) = (204709625141) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (29244232163) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (3655529021)) * (6442450944000000000000) = (25588703147) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (3655529021) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((119415285547 : Int) * (68719476736) - (11741295013) * (549755813888)) * (549755813888) = (25484925443) * (549755813888) * (68719476736) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (119415285547) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (11741295013) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (25484925443) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((238830571099 : Int) * (1099511627776) - (187860720203) * (1099511627776)) * (68719476736) = (3185615681) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (238830571099) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (187860720203) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3185615681) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25484925443) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (3185615681) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (25484925443)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (25484925443) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (3185615681)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (3185615681) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((187860720203 : Int) * (549755813888) - (72093446677) * (1099511627776)) * (1099511627776) = (43673826849) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (187860720203) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (72093446677) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (43673826849) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((11741295013 : Int) * (549755813888) - (72093446675) * (68719476736)) * (549755813888) = (21836913429) * (68719476736) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (11741295013) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (72093446675) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (21836913429) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (43673826849) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (21836913429) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (43673826849)) * (5497558138880000000000) = (62717162180205395599) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (43673826849) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (62717162180205395599) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (21836913429)) * (2748779069440000000000) = (31358581096564857179) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (21836913429) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (31358581096564857179) (2748779069440000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (62717162180205395599) (5497558138880000000000)), (Li2Lean.P0.Q11Data.N3.frac (31358581096564857179) (2748779069440000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((72093446675 : Int) * (549755813888) - (53703654695) * (549755813888)) * (137438953472) = (4597447995) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (72093446675) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (53703654695) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (4597447995) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((72093446677 : Int) * (549755813888) - (53703654693) * (549755813888)) * (34359738368) = (1149361999) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (72093446677) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (53703654693) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1149361999) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4597447995) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (1149361999) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (4597447995)) * (3435973836800000000000) = (63426127275159087957) * (375000000000) * (137438953472) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (4597447995) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (63426127275159087957) (3435973836800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (1149361999)) * (12884901888000000000000) = (237847977333581363471) * (375000000000) * (34359738368) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1149361999) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (237847977333581363471) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (63426127275159087957) (3435973836800000000000)), (Li2Lean.P0.Q11Data.N3.frac (237847977333581363471) (12884901888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0377 : ((53703654693 : Int) * (1099511627776) - (76899930805) * (549755813888)) * (1099511627776) = (30507378581) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (53703654693) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (76899930805) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (30507378581) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((53703654695 : Int) * (1099511627776) - (76899930789) * (549755813888)) * (1099511627776) = (30507378601) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (53703654695) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (76899930789) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (30507378601) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30507378581) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (30507378601) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (30507378581)) * (8246337208320000000000) = (159159551704175095297) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (30507378581) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (159159551704175095297) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (30507378601)) * (8246337208320000000000) = (159159551808516772037) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (30507378601) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (159159551808516772037) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (159159551704175095297) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (159159551808516772037) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((76899930789 : Int) * (1099511627776) - (51789279683) * (1099511627776)) * (549755813888) = (12555325553) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (76899930789) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (51789279683) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12555325553) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((76899930805 : Int) * (137438953472) - (6473659941) * (1099511627776)) * (1099511627776) = (25110651277) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (76899930805) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (6473659941) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (25110651277) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12555325553) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (25110651277) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (12555325553)) * (51539607552000000000000) = (1009632756969032521643) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (12555325553) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1009632756969032521643) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (25110651277)) * (103079215104000000000000) = (2019265527688979005087) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (25110651277) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2019265527688979005087) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1009632756969032521643) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2019265527688979005087) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((6473659941 : Int) * (549755813888) - (15466528031) * (137438953472)) * (549755813888) = (10428111733) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (6473659941) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (15466528031) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10428111733) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((51789279683 : Int) * (1099511627776) - (30933056055) * (1099511627776)) * (274877906944) = (5214055907) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (51789279683) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (30933056055) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5214055907) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10428111733) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (5214055907) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (10428111733)) * (51539607552000000000000) = (977635474958321888267) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10428111733) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (977635474958321888267) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (5214055907)) * (25769803776000000000000) = (488817741276035944093) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5214055907) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (488817741276035944093) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (977635474958321888267) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (488817741276035944093) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0532 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((30933056055 : Int) * (1099511627776) - (12941432421) * (1099511627776)) * (549755813888) = (8995811817) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (30933056055) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (12941432421) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (8995811817) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((15466528031 : Int) * (1099511627776) - (12941432417) * (549755813888)) * (1099511627776) = (17991623645) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (15466528031) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (12941432417) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17991623645) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8995811817) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (17991623645) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (8995811817)) * (17179869184000000000000) = (281119119278251396061) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (8995811817) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (281119119278251396061) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (17991623645)) * (20615843020800000000000) = (337342943340151675271) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17991623645) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (337342943340151675271) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (281119119278251396061) (17179869184000000000000)), (Li2Lean.P0.Q11Data.N3.frac (337342943340151675271) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0576 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((926554239393 : Int) * (549755813888) - (402568776857) * (549755813888)) * (68719476736) = (65498182817) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (926554239393) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (402568776857) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (65498182817) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((231638559849 : Int) * (1099511627776) - (805137553709) * (137438953472)) * (1099511627776) = (1047970925083) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (231638559849) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (805137553709) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1047970925083) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (65498182817) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (1047970925083) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (65498182817)) * (12884901888000000000000) = (9556783578200309988247) * (187500000000) * (68719476736) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (65498182817) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (9556783578200309988247) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (1047970925083)) * (206158430208000000000000) = (152908537252809960360653) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (1047970925083) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (152908537252809960360653) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9556783578200309988247) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (152908537252809960360653) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0619 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0620 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0621 : ((1618755823245 : Int) * (137438953472) - (231638559849) * (549755813888)) * (549755813888) = (692201583849) * (549755813888) * (137438953472) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1618755823245) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (231638559849) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (692201583849) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((3237511646497 : Int) * (549755813888) - (926554239393) * (1099511627776)) * (1099511627776) = (1384403167711) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (3237511646497) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (926554239393) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1384403167711) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (692201583849) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1384403167711) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (692201583849)) * (54975581388800000000000) = (15045663072994686766423) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (692201583849) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (15045663072994686766423) (54975581388800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (1384403167711)) * (329853488332800000000000) = (90273978438815822877091) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1384403167711) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (90273978438815822877091) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15045663072994686766423) (54975581388800000000000)), (Li2Lean.P0.Q11Data.N3.frac (90273978438815822877091) (329853488332800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((610873409197 : Int) * (1099511627776) - (3237511646497) * (137438953472)) * (1099511627776) = (1649475627079) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (610873409197) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (3237511646497) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1649475627079) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((4886987273611 : Int) * (549755813888) - (1618755823245) * (1099511627776)) * (1099511627776) = (1649475627121) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (4886987273611) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1618755823245) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1649475627121) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F03.g q11EdgeS005G004082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1649475627079) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1649475627121) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1649475627079)) * (549755813888000000000000) = (3676975750961855411531) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1649475627079) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3676975750961855411531) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1649475627121)) * (549755813888000000000000) = (3676975751055480912269) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1649475627121) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3676975751055480912269) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F03.g q11EdgeS005G004082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3676975750961855411531) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3676975751055480912269) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((211025758381 : Int) * (1099511627776) - (4886987273611) * (34359738368)) * (1099511627776) = (1865836994581) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (211025758381) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (4886987273611) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1865836994581) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((6752824268201 : Int) * (137438953472) - (610873409197) * (1099511627776)) * (1099511627776) = (1865836994625) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (6752824268201) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (610873409197) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (1865836994625) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F04.g q11EdgeS005G004082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1865836994581) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1865836994625) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1865836994581)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1865836994581) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1865836994625)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1865836994625) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F04.g q11EdgeS005G004082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (34979789174070916218880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (8744947293517729054720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((844738903633 : Int) * (34979789174070916218880000000000000000000000000) - (154275495129648336940200902658177047546304977257) * (1099511627776)) * (8744947293517729054720000000000000000000000000) = (-31850257078015114245645944856497801734903881033) * (1099511627776) * (34979789174070916218880000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (844738903633) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (154275495129648336940200902658177047546304977257) (34979789174070916218880000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-31850257078015114245645944856497801734903881033) (8744947293517729054720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (279838313392567329751040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (279838313392567329751040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((211184725915 : Int) * (279838313392567329751040000000000000000000000000) - (1234203960561775183885040607516155328378795638639) * (274877906944)) * (279838313392567329751040000000000000000000000000) = (-1019208226014200334712746090809688653574108138639) * (274877906944) * (279838313392567329751040000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (211184725915) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (1234203960561775183885040607516155328378795638639) (279838313392567329751040000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1019208226014200334712746090809688653574108138639) (279838313392567329751040000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082E0.g q11EdgeS005G004082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-31850257078015114245645944856497801734903881033) (8744947293517729054720000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1019208226014200334712746090809688653574108138639) (279838313392567329751040000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (51539607552000000000000) + (204709625141) * (1)) * (51539607552000000000000) = (204709625141) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (6442450944000000000000) + (25588703147) * (1)) * (6442450944000000000000) = (25588703147) * (1) * (6442450944000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((204709625141 : Int) * (1) + (0) * (51539607552000000000000)) * (51539607552000000000000) = (204709625141) * (51539607552000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((25588703147 : Int) * (1) + (0) * (6442450944000000000000)) * (6442450944000000000000) = (25588703147) * (6442450944000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((204709625141 : Int) * (5497558138880000000000) + (62717162180205395599) * (51539607552000000000000)) * (412316860416000000000000) = (4703787165153081671053) * (51539607552000000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (204709625141) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (62717162180205395599) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4703787165153081671053) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (2748779069440000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((25588703147 : Int) * (2748779069440000000000) + (31358581096564857179) * (6442450944000000000000)) * (206158430208000000000000) = (2351893583061202789129) * (6442450944000000000000) * (2748779069440000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (25588703147) (6442450944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (31358581096564857179) (2748779069440000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2351893583061202789129) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4703787165153081671053) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2351893583061202789129) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((4703787165153081671053 : Int) * (3435973836800000000000) + (63426127275159087957) * (412316860416000000000000)) * (412316860416000000000000) = (12314922438172172225893) * (412316860416000000000000) * (3435973836800000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (4703787165153081671053) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (63426127275159087957) (3435973836800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12314922438172172225893) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((2351893583061202789129 : Int) * (12884901888000000000000) + (237847977333581363471) * (206158430208000000000000)) * (13743895347200000000000) = (410497414693233640311) * (206158430208000000000000) * (12884901888000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (2351893583061202789129) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (237847977333581363471) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (410497414693233640311) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12314922438172172225893) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (410497414693233640311) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((12314922438172172225893 : Int) * (8246337208320000000000) + (159159551704175095297) * (412316860416000000000000)) * (137438953472000000000000) = (6757633341126975663581) * (412316860416000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (12314922438172172225893) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (159159551704175095297) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6757633341126975663581) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((410497414693233640311 : Int) * (8246337208320000000000) + (159159551808516772037) * (13743895347200000000000)) * (20615843020800000000000) = (1013645001561142390559) * (13743895347200000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (410497414693233640311) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (159159551808516772037) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1013645001561142390559) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6757633341126975663581) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1013645001561142390559) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((6757633341126975663581 : Int) * (51539607552000000000000) + (1009632756969032521643) * (137438953472000000000000)) * (412316860416000000000000) = (28349962079133187163887) * (137438953472000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (6757633341126975663581) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1009632756969032521643) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (28349962079133187163887) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((1013645001561142390559 : Int) * (103079215104000000000000) + (2019265527688979005087) * (20615843020800000000000)) * (51539607552000000000000) = (3543745267747345478941) * (20615843020800000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (1013645001561142390559) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2019265527688979005087) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3543745267747345478941) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (28349962079133187163887) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3543745267747345478941) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((28349962079133187163887 : Int) * (51539607552000000000000) + (977635474958321888267) * (412316860416000000000000)) * (412316860416000000000000) = (36171045878799762270023) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (28349962079133187163887) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (977635474958321888267) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (36171045878799762270023) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((3543745267747345478941 : Int) * (25769803776000000000000) + (488817741276035944093) * (51539607552000000000000)) * (17179869184000000000000) = (1507126916766472455709) * (51539607552000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (3543745267747345478941) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (488817741276035944093) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1507126916766472455709) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (36171045878799762270023) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1507126916766472455709) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((36171045878799762270023 : Int) * (17179869184000000000000) + (281119119278251396061) * (412316860416000000000000)) * (412316860416000000000000) = (42917904741477795775487) * (412316860416000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (36171045878799762270023) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (281119119278251396061) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (42917904741477795775487) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((1507126916766472455709 : Int) * (20615843020800000000000) + (337342943340151675271) * (17179869184000000000000)) * (103079215104000000000000) = (10729476217299593110609) * (17179869184000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (1507126916766472455709) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (337342943340151675271) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10729476217299593110609) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (42917904741477795775487) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (10729476217299593110609) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (42917904741477795775487)) * (206158430208000000000000) = (42917904741477795775487) * (1) * (412316860416000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (42917904741477795775487) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (42917904741477795775487) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (10729476217299593110609)) * (51539607552000000000000) = (10729476217299593110609) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (10729476217299593110609) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (10729476217299593110609) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (42917904741477795775487) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (10729476217299593110609) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (8744947293517729054720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (6716119521421615914024960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-31850257078015114245645944856497801734903881033 : Int) * (51539607552000000000000) - (10729476217299593110609) * (8744947293517729054720000000000000000000000000)) * (6716119521421615914024960000000000000000000000000) = (-25859154078938754699636718428548617371040213836469) * (8744947293517729054720000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-31850257078015114245645944856497801734903881033) (8744947293517729054720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (10729476217299593110609) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-25859154078938754699636718428548617371040213836469) (6716119521421615914024960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (279838313392567329751040000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (26864478085686463656099840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-1019208226014200334712746090809688653574108138639 : Int) * (206158430208000000000000) - (42917904741477795775487) * (279838313392567329751040000000000000000000000000)) * (26864478085686463656099840000000000000000000000000) = (-103436616252812568322033691453316680854890504356219) * (279838313392567329751040000000000000000000000000) * (206158430208000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-1019208226014200334712746090809688653574108138639) (279838313392567329751040000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (42917904741477795775487) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-103436616252812568322033691453316680854890504356219) (26864478085686463656099840000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082E0.g q11EdgeS005G004082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25859154078938754699636718428548617371040213836469) (6716119521421615914024960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-103436616252812568322033691453316680854890504356219) (26864478085686463656099840000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (12884901888000000000000) + (9556783578200309988247) * (1)) * (12884901888000000000000) = (9556783578200309988247) * (1) * (12884901888000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (9556783578200309988247) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9556783578200309988247) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (206158430208000000000000) + (152908537252809960360653) * (1)) * (206158430208000000000000) = (152908537252809960360653) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (152908537252809960360653) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (152908537252809960360653) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9556783578200309988247) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (152908537252809960360653) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (54975581388800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((9556783578200309988247 : Int) * (54975581388800000000000) + (15045663072994686766423) * (12884901888000000000000)) * (824633720832000000000000) = (837319095099740140744153) * (12884901888000000000000) * (54975581388800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (9556783578200309988247) (12884901888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (15045663072994686766423) (54975581388800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (837319095099740140744153) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((152908537252809960360653 : Int) * (329853488332800000000000) + (90273978438815822877091) * (206158430208000000000000)) * (549755813888000000000000) = (558212730072186265756893) * (206158430208000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (152908537252809960360653) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (90273978438815822877091) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (558212730072186265756893) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (837319095099740140744153) (824633720832000000000000)), (Li2Lean.P0.Q11Data.N3.frac (558212730072186265756893) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((837319095099740140744153 : Int) * (549755813888000000000000) + (3676975750961855411531) * (824633720832000000000000)) * (1649267441664000000000000) = (1685669117452365847722899) * (824633720832000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (837319095099740140744153) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3676975750961855411531) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1685669117452365847722899) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((558212730072186265756893 : Int) * (549755813888000000000000) + (3676975751055480912269) * (549755813888000000000000)) * (274877906944000000000000) = (280944852911620873334581) * (549755813888000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (558212730072186265756893) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3676975751055480912269) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (280944852911620873334581) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F03.g q11EdgeS005G004082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1685669117452365847722899) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (280944852911620873334581) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((1685669117452365847722899 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (1685669117452365847722899) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (1685669117452365847722899) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (1685669117452365847722899) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((280944852911620873334581 : Int) * (1) + (0) * (274877906944000000000000)) * (274877906944000000000000) = (280944852911620873334581) * (274877906944000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (280944852911620873334581) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (280944852911620873334581) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F03.g q11EdgeS005G004082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F04.g q11EdgeS005G004082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1685669117452365847722899) (1649267441664000000000000)), (Li2Lean.P0.Q11Data.N3.frac (280944852911620873334581) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (6716119521421615914024960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (107457912342745854624399360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-25859154078938754699636718428548617371040213836469 : Int) * (274877906944000000000000) - (280944852911620873334581) * (6716119521421615914024960000000000000000000000000)) * (107457912342745854624399360000000000000000000000000) = (-523576126413172256475452645479522727652052356930379) * (6716119521421615914024960000000000000000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-25859154078938754699636718428548617371040213836469) (6716119521421615914024960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (280944852911620873334581) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-523576126413172256475452645479522727652052356930379) (107457912342745854624399360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (26864478085686463656099840000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (71638608228497236416266240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-103436616252812568322033691453316680854890504356219 : Int) * (1649267441664000000000000) - (1685669117452365847722899) * (26864478085686463656099840000000000000000000000000)) * (71638608228497236416266240000000000000000000000000) = (-349050750773514269666631338369847967421740482319709) * (26864478085686463656099840000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-103436616252812568322033691453316680854890504356219) (26864478085686463656099840000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1685669117452365847722899) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-349050750773514269666631338369847967421740482319709) (71638608228497236416266240000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082E0.g q11EdgeS005G004082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F03.g q11EdgeS005G004082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F04.g q11EdgeS005G004082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-523576126413172256475452645479522727652052356930379) (107457912342745854624399360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-349050750773514269666631338369847967421740482319709) (71638608228497236416266240000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-89510821943) * (51539607552000000000000)) * (51539607552000000000000) = (8657833349003583314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-89510821943) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (8657833349003583314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-89510822025) * (103079215104000000000000)) * (103079215104000000000000) = (17315666705779219454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-89510822025) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (17315666705779219454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G004082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8657833349003583314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17315666705779219454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (8657833349003583314171)) * (25769803776000000000000) = (8657833349003583314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (8657833349003583314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8657833349003583314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (17315666705779219454039)) * (51539607552000000000000) = (17315666705779219454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17315666705779219454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (17315666705779219454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G004082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8657833349003583314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (17315666705779219454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (107457912342745854624399360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (35819304114248618208133120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-523576126413172256475452645479522727652052356930379 : Int) * (51539607552000000000000) - (17315666705779219454039) * (107457912342745854624399360000000000000000000000000)) * (35819304114248618208133120000000000000000000000000) = (-186559520881448831907884111035722902666563025226793) * (107457912342745854624399360000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-523576126413172256475452645479522727652052356930379) (107457912342745854624399360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (17315666705779219454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-186559520881448831907884111035722902666563025226793) (35819304114248618208133120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (71638608228497236416266240000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (214915824685491709248798720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-349050750773514269666631338369847967421740482319709 : Int) * (25769803776000000000000) - (8657833349003583314171) * (71638608228497236416266240000000000000000000000000)) * (214915824685491709248798720000000000000000000000000) = (-1119357124750482481495032728976961730453580821959127) * (71638608228497236416266240000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-349050750773514269666631338369847967421740482319709) (71638608228497236416266240000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (8657833349003583314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1119357124750482481495032728976961730453580821959127) (214915824685491709248798720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082E0.g q11EdgeS005G004082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F03.g q11EdgeS005G004082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F04.g q11EdgeS005G004082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G004082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-186559520881448831907884111035722902666563025226793) (35819304114248618208133120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1119357124750482481495032728976961730453580821959127) (214915824685491709248798720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G004082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-186559520881448831907884111035722902666563025226793) (35819304114248618208133120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1119357124750482481495032728976961730453580821959127) (214915824685491709248798720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G004082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082E0.g q11EdgeS005G004082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F03.g q11EdgeS005G004082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F04.g q11EdgeS005G004082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G004082FS48.v))) q11EdgeS005G004082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082E0.g q11EdgeS005G004082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G004082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F00.g q11EdgeS005G004082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P00.g q11EdgeS005G004082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P01.g q11EdgeS005G004082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P02.g q11EdgeS005G004082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P03.g q11EdgeS005G004082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P04.g q11EdgeS005G004082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P05.g q11EdgeS005G004082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P06.g q11EdgeS005G004082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082P07.g q11EdgeS005G004082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F01.g q11EdgeS005G004082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F02.g q11EdgeS005G004082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F03.g q11EdgeS005G004082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G004082F04.g q11EdgeS005G004082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G004082FS48.v))) = q11EdgeS005G004082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G004082DCore_exact : q11DIcore q11EdgeS005G004082Xp q11EdgeS005G004082Yp q11EdgeS005G004082PE q11EdgeS005G004082FE q11EdgeS005G004082E0 q11EdgeS005G004082E2 q11LiteralS005G004082FS48 = q11EdgeS005G004082D := by
  refine q11DICore082_exact q11EdgeS005G004082Xp q11EdgeS005G004082Yp q11EdgeS005G004082PE q11EdgeS005G004082FE q11EdgeS005G004082E0 q11EdgeS005G004082E2 q11LiteralS005G004082FS48 q11EdgeGlobals082L11 q11EdgeS005G004082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G004082Xp = N3.frac (-134449338439650000) (106749844891573841) := by simp only [q11EdgeS005G004082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G004082Yp = N3.frac (4179285519829590411) (21349968978314768200) := by simp only [q11EdgeS005G004082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G004082FS48.c0 = N3.frac (-8799698429226246875630883042629446233233553715862105054617853550262108661115586646067248951464425542005359707667630759937333694100581133432519453255894141131166673660277538363780551649317605104612210007500986398257810456512586577475402283413069945140608152556070773250867058993381224804627343215652989334155779076032051369823365854219985183432315360228298433050102745993605051376147391714088752421160336232413898740443005816767508149499375743215596017916540526464772913500786240251332693943233834566685723370249953486031775927705769507941928176741514939204483911177737269496192298886262509820491707610116174259248147493740300563740309048441279204642923898945598203698113291100097265537569681868033714327815420680297026675198293120539418997933997844694087150401012697727745916348212978441454341418096187637688465434879) (22994720116778897854305113601750412393409394774434545074078864229705308073799899644453258335763447703360835812813048058390401004318224473169013868830536010523870785634162432228775636341883267330536408160636530990785565226708990273546139997295060244565443084941986941194543355911163733462009357947309154338381732943709971945392112732657793683684524939638332429759489108636045113386933777281701826751339104443354403154847743169240318574199170042882358614002561020180396293950787936830697331821317513781012758239355121556174054779649897724116864337117428401269562036121261056533357031122383802886157359386848917508364127562403569550237614475793522436921656299071775982517543509266542137817439242910435723332589388945506457965604599952484033041770109869940821711260532979244129955785163991509768708717231812362311534565121) := by simp only [q11LiteralS005G004082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G004082FS48.c1 = N3.frac (2073847519483279708149398493213857689791419861716063312589472662620853952253806227867623526602044977904059874439922824032440212667730011002373884721319603992491402250784095751728123044155059056431282895558721263006278531406509734409654245026416548561923419788927449869043830064197107675872627243189128389092371860168322413501801763338486689404691534222133924275118108743289409957243154981366634005794545944522645711903678248828255850883200916792161664120113989055734693828948169560533170293691403821375655802608707872496693597637827302079508222509063080561505438174261744482657565555115121689989326997437539214449432197643452959057120886071402733289948144864597064289492818703558406966925716841231370311432413803625275562309096788499890551102570794536892964660125371962769041809175900383776071911789622504602733727455471898046805400239) (2454682805791300065675536113098603169786079021231320059396823155002344321045947591707128784054173542617812235015455075997764470645135889818031395974995318775316733634188179246620192010608454274297111834984438638089981465773231341631538018930580831190049369682047322131171236227413354476273383510039323288420471552123515651274721030397121381278223635668652335990607615102127279415322505154821481083905912883835746615554756572098589753887167710269562626541588785130437868836539192633627860399752067310974543546368851620188860673435080241102298254904479961436399657066659683800624505805780888728364316089396260234537033582107036151957133204239092697212318972153450753581962544302131044072828206262412782023570274221238180866808980829309217006604411542700933302644023794695912450707655374990623964856901812734146577629484653101953194599761) := by simp only [q11LiteralS005G004082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G004082FS48.s0 = N3.frac (-21244351268129353099266084590657770078322358655635605027749656252857909935420451529058753561753966489917790896927017609073964687323969942718805343998278966574255899257550254146219527104545131184063929610799189943075898493018775528414299583269513878248029744873180008592013257828155118925964997790766913197569509832879282033931485794134138056773748177508241208807837138748535351280731862693283111054514857028046272642596654060538385364927389385235518374893359147918811334237987733546991539188030789305734614756016269711353934718393445626719231400482340192850624946520636279989114909255306302971014803182094971637014079700662232869496144376611594427902254234713471428855452919800896662493401050517389844811986854157666437278312906049821116440397254477708349695150671790671993818607038132436784526913360305875624000000000) (22994720116778897854305113601750412393409394774434545074078864229705308073799899644453258335763447703360835812813048058390401004318224473169013868830536010523870785634162432228775636341883267330536408160636530990785565226708990273546139997295060244565443084941986941194543355911163733462009357947309154338381732943709971945392112732657793683684524939638332429759489108636045113386933777281701826751339104443354403154847743169240318574199170042882358614002561020180396293950787936830697331821317513781012758239355121556174054779649897724116864337117428401269562036121261056533357031122383802886157359386848917508364127562403569550237614475793522436921656299071775982517543509266542137817439242910435723332589388945506457965604599952484033041770109869940821711260532979244129955785163991509768708717231812362311534565121) := by simp only [q11LiteralS005G004082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G004082FS48.s1 = N3.frac (-1313249459539388939227625529461419562171481117757408499086519847825338841850584042621603125004582913863612376238282611568023533205638407757155822876126667130591164919242950423431020371924898027335625422089744302359154188010450730135528873862319514009862687786935843797701220274636033311605372530062021212090355965367812584623176903957953054578103787710553669114223868030780099823536589471091796286429189449288181154080328996113582723291801566229710552030898599521601069232156464454735746483896746532881067833445668357711476923788175964738881316717588496371162083028793979397435231447534271994605133013819091056869885749570170351910936059118292945278983226568049417833086791605613543796450063616360163544920944041753469555029728954241680398818140487282375287656571621167998884754672293281857428068594278501934318564022355424220500000000) (2454682805791300065675536113098603169786079021231320059396823155002344321045947591707128784054173542617812235015455075997764470645135889818031395974995318775316733634188179246620192010608454274297111834984438638089981465773231341631538018930580831190049369682047322131171236227413354476273383510039323288420471552123515651274721030397121381278223635668652335990607615102127279415322505154821481083905912883835746615554756572098589753887167710269562626541588785130437868836539192633627860399752067310974543546368851620188860673435080241102298254904479961436399657066659683800624505805780888728364316089396260234537033582107036151957133204239092697212318972153450753581962544302131044072828206262412782023570274221238180866808980829309217006604411542700933302644023794695912450707655374990623964856901812734146577629484653101953194599761) := by simp only [q11LiteralS005G004082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G004082FS48.v.lo = N3.frac (-89510822025) (1099511627776) := by simp only [q11LiteralS005G004082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G004082FS48.v.hi = N3.frac (-89510821943) (1099511627776) := by simp only [q11LiteralS005G004082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G004082FS48.d.lo = N3.frac (44402823877) (137438953472) := by simp only [q11LiteralS005G004082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G004082FS48.d.hi = N3.frac (355222591873) (1099511627776) := by simp only [q11LiteralS005G004082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G004082P00.g.lo = N3.frac (297319035425) (1099511627776) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G004082P00.g.hi = N3.frac (148659517715) (549755813888) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G004082P00.l.lo = N3.frac (249141774831) (549755813888) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G004082P00.l.hi = N3.frac (996567099327) (2199023255552) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G004082P00.a.lo = N3.frac (26499583539) (34359738368) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G004082P00.a.hi = N3.frac (423993336625) (549755813888) := by simp only [q11EdgeS005G004082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G004082PE.getD 0 dflt).g.lo = q11EdgeS005G004082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G004082PE.getD 0 dflt).g.lo = N3.frac (297319035425) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G004082PE.getD 0 dflt).g.hi = q11EdgeS005G004082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G004082PE.getD 0 dflt).g.hi = N3.frac (148659517715) (549755813888) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G004082PE.getD 0 dflt).l.lo = q11EdgeS005G004082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G004082PE.getD 0 dflt).l.lo = N3.frac (249141774831) (549755813888) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G004082PE.getD 0 dflt).l.hi = q11EdgeS005G004082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G004082PE.getD 0 dflt).l.hi = N3.frac (996567099327) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G004082PE.getD 0 dflt).a.lo = q11EdgeS005G004082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G004082PE.getD 0 dflt).a.lo = N3.frac (26499583539) (34359738368) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G004082PE.getD 0 dflt).a.hi = q11EdgeS005G004082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G004082PE.getD 0 dflt).a.hi = N3.frac (423993336625) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (106749844891573841 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-134449338439650000 : Int) * 1 < (0 : Int) * 106749844891573841 := by decide +kernel
  have hBridge38 : q11EdgeS005G004082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-134449338439650000 : Int) * (996567099327 : Int) * (14671586965196234018051325952 : Int) = (-8374236700952257546569721875 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) = N3.frac (-8374236700952257546569721875) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-134449338439650000 : Int) * (249141774831 : Int) * (3667896741299058504512831488 : Int) = (-2093559175231762073903071875 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge48 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) = N3.frac (-2093559175231762073903071875) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1 : Int) := by decide +kernel
  have hInt50 : 0 < (21349968978314768200 : Int) := by decide +kernel
  have hInt51 : (0 : Int) * 21349968978314768200 ≤ (4179285519829590411 : Int) * 1 := by decide +kernel
  have hBridge52 : (0 : Rat) ≤ q11EdgeS005G004082Yp := by simpa only [hBridge1, hBridge6] using N3.le hInt49 hInt50 hInt51
  have hInt53 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (733579348259811700902566297600 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (4179285519829590411 : Int) * (26499583539 : Int) * (733579348259811700902566297600 : Int) = (110749325766057272140447844529 : Int) * 21349968978314768200 * 34359738368 := by decide +kernel
  have hBridge57 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo) = N3.frac (110749325766057272140447844529) (733579348259811700902566297600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (469490782886279488577642430464 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (4179285519829590411 : Int) * (423993336625 : Int) * (469490782886279488577642430464 : Int) = (70879568490443825590679804115 : Int) * 21349968978314768200 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi) = N3.frac (70879568490443825590679804115) (469490782886279488577642430464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (733579348259811700902566297600 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (733579348259811700902566297600 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-8374236700952257546569721875 : Int) * 733579348259811700902566297600 + (110749325766057272140447844529 : Int) * 14671586965196234018051325952) * (733579348259811700902566297600 : Int) = (-307962509281555605188038249221 : Int) * 14671586965196234018051325952 * 733579348259811700902566297600 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) = N3.frac (-307962509281555605188038249221) (733579348259811700902566297600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (469490782886279488577642430464 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (469490782886279488577642430464 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-2093559175231762073903071875 : Int) * 469490782886279488577642430464 + (70879568490443825590679804115 : Int) * 3667896741299058504512831488) * (469490782886279488577642430464 : Int) = (-197096005939221719868913395885 : Int) * 3667896741299058504512831488 * 469490782886279488577642430464 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) = N3.frac (-197096005939221719868913395885) (469490782886279488577642430464) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G004082P01.g.lo = N3.frac (119415285547) (549755813888) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G004082P01.g.hi = N3.frac (238830571099) (1099511627776) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G004082P01.l.lo = N3.frac (875278355605) (2199023255552) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G004082P01.l.hi = N3.frac (875278355607) (2199023255552) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G004082P01.a.lo = N3.frac (781756197245) (1099511627776) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G004082P01.a.hi = N3.frac (781756197247) (1099511627776) := by simp only [q11EdgeS005G004082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G004082PE.getD 1 dflt).g.lo = q11EdgeS005G004082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G004082PE.getD 1 dflt).g.lo = N3.frac (119415285547) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G004082PE.getD 1 dflt).g.hi = q11EdgeS005G004082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G004082PE.getD 1 dflt).g.hi = N3.frac (238830571099) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G004082PE.getD 1 dflt).l.lo = q11EdgeS005G004082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G004082PE.getD 1 dflt).l.lo = N3.frac (875278355605) (2199023255552) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G004082PE.getD 1 dflt).l.hi = q11EdgeS005G004082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G004082PE.getD 1 dflt).l.hi = N3.frac (875278355607) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G004082PE.getD 1 dflt).a.lo = q11EdgeS005G004082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G004082PE.getD 1 dflt).a.lo = N3.frac (781756197245) (1099511627776) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G004082PE.getD 1 dflt).a.hi = q11EdgeS005G004082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G004082PE.getD 1 dflt).a.hi = N3.frac (781756197247) (1099511627776) := hBridge89.trans hBridge78
  have hInt91 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-134449338439650000 : Int) * (875278355607 : Int) * (14671586965196234018051325952 : Int) = (-7355037241369116700538596875 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) = N3.frac (-7355037241369116700538596875) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-134449338439650000 : Int) * (875278355605 : Int) * (14671586965196234018051325952 : Int) = (-7355037241352310533233640625 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge100 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) = N3.frac (-7355037241352310533233640625) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (4179285519829590411 : Int) * (781756197245 : Int) * (4694907828862794885776424304640 : Int) = (653436471036614728025855323539 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge105 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo) = N3.frac (653436471036614728025855323539) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (4179285519829590411 : Int) * (781756197247 : Int) * (23474539144313974428882121523200 : Int) = (3267182355191432211168935798517 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge110 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi) = N3.frac (3267182355191432211168935798517) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-7355037241369116700538596875 : Int) * 4694907828862794885776424304640 + (653436471036614728025855323539 : Int) * 14671586965196234018051325952) * (4694907828862794885776424304640 : Int) = (-1700175446201502616146495676461 : Int) * 14671586965196234018051325952 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) = N3.frac (-1700175446201502616146495676461) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-7355037241352310533233640625 : Int) * 23474539144313974428882121523200 + (3267182355191432211168935798517 : Int) * 14671586965196234018051325952) * (23474539144313974428882121523200 : Int) = (-8500877230972264642004889201483 : Int) * 14671586965196234018051325952 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) = N3.frac (-8500877230972264642004889201483) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G004082P02.g.lo = N3.frac (187860720203) (1099511627776) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G004082P02.g.hi = N3.frac (11741295013) (68719476736) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G004082P02.l.lo = N3.frac (189084858623) (549755813888) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G004082P02.l.hi = N3.frac (378169717247) (1099511627776) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G004082P02.a.lo = N3.frac (176967398163) (274877906944) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G004082P02.a.hi = N3.frac (353934796327) (549755813888) := by simp only [q11EdgeS005G004082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G004082PE.getD 2 dflt).g.lo = q11EdgeS005G004082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G004082PE.getD 2 dflt).g.lo = N3.frac (187860720203) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G004082PE.getD 2 dflt).g.hi = q11EdgeS005G004082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G004082PE.getD 2 dflt).g.hi = N3.frac (11741295013) (68719476736) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G004082PE.getD 2 dflt).l.lo = q11EdgeS005G004082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G004082PE.getD 2 dflt).l.lo = N3.frac (189084858623) (549755813888) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G004082PE.getD 2 dflt).l.hi = q11EdgeS005G004082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G004082PE.getD 2 dflt).l.hi = N3.frac (378169717247) (1099511627776) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G004082PE.getD 2 dflt).a.lo = q11EdgeS005G004082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G004082PE.getD 2 dflt).a.lo = N3.frac (176967398163) (274877906944) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G004082PE.getD 2 dflt).a.hi = q11EdgeS005G004082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G004082PE.getD 2 dflt).a.hi = N3.frac (353934796327) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-134449338439650000 : Int) * (378169717247 : Int) * (7335793482598117009025662976 : Int) = (-3177791768860540542102721875 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge143 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) = N3.frac (-3177791768860540542102721875) (7335793482598117009025662976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-134449338439650000 : Int) * (189084858623 : Int) * (3667896741299058504512831488 : Int) = (-1588895884426068729225121875 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge148 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) = N3.frac (-1588895884426068729225121875) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (4179285519829590411 : Int) * (176967398163 : Int) * (5868634786078493607220530380800 : Int) = (739597284624543558172643814993 : Int) * 21349968978314768200 * 274877906944 := by decide +kernel
  have hBridge153 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo) = N3.frac (739597284624543558172643814993) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (4179285519829590411 : Int) * (353934796327 : Int) * (11737269572156987214441060761600 : Int) = (1479194569253266401865117220397 : Int) * 21349968978314768200 * 549755813888 := by decide +kernel
  have hBridge158 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi) = N3.frac (1479194569253266401865117220397) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-3177791768860540542102721875 : Int) * 5868634786078493607220530380800 + (739597284624543558172643814993 : Int) * 7335793482598117009025662976) * (5868634786078493607220530380800 : Int) = (-1802636130463888875509533685007 : Int) * 7335793482598117009025662976 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) = N3.frac (-1802636130463888875509533685007) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-1588895884426068729225121875 : Int) * 11737269572156987214441060761600 + (1479194569253266401865117220397 : Int) * 3667896741299058504512831488) * (11737269572156987214441060761600 : Int) = (-3605272260910153531655272779603 : Int) * 3667896741299058504512831488 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) = N3.frac (-3605272260910153531655272779603) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G004082P03.g.lo = N3.frac (72093446675) (549755813888) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G004082P03.g.hi = N3.frac (72093446677) (549755813888) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G004082P03.l.lo = N3.frac (20071349271) (68719476736) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G004082P03.l.hi = N3.frac (321141588337) (1099511627776) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G004082P03.a.lo = N3.frac (625710006783) (1099511627776) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G004082P03.a.hi = N3.frac (625710006785) (1099511627776) := by simp only [q11EdgeS005G004082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G004082PE.getD 3 dflt).g.lo = q11EdgeS005G004082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G004082PE.getD 3 dflt).g.lo = N3.frac (72093446675) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G004082PE.getD 3 dflt).g.hi = q11EdgeS005G004082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G004082PE.getD 3 dflt).g.hi = N3.frac (72093446677) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G004082PE.getD 3 dflt).l.lo = q11EdgeS005G004082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G004082PE.getD 3 dflt).l.lo = N3.frac (20071349271) (68719476736) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G004082PE.getD 3 dflt).l.hi = q11EdgeS005G004082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G004082PE.getD 3 dflt).l.hi = N3.frac (321141588337) (1099511627776) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G004082PE.getD 3 dflt).a.lo = q11EdgeS005G004082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G004082PE.getD 3 dflt).a.lo = N3.frac (625710006783) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G004082PE.getD 3 dflt).a.hi = q11EdgeS005G004082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G004082PE.getD 3 dflt).a.hi = N3.frac (625710006785) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-134449338439650000 : Int) * (321141588337 : Int) * (7335793482598117009025662976 : Int) = (-2698579631085504388647628125 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge191 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) = N3.frac (-2698579631085504388647628125) (7335793482598117009025662976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (458487092662382313064103936 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-134449338439650000 : Int) * (20071349271 : Int) * (458487092662382313064103936 : Int) = (-168661226942318831562196875 : Int) * 106749844891573841 * 68719476736 := by decide +kernel
  have hBridge196 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) = N3.frac (-168661226942318831562196875) (458487092662382313064103936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (4179285519829590411 : Int) * (625710006783 : Int) * (23474539144313974428882121523200 : Int) = (2615020770960666697070921757813 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo) = N3.frac (2615020770960666697070921757813) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (4179285519829590411 : Int) * (625710006785 : Int) * (4694907828862794885776424304640 : Int) = (523004154193805053622116187727 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi) = N3.frac (523004154193805053622116187727) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-2698579631085504388647628125 : Int) * 23474539144313974428882121523200 + (2615020770960666697070921757813 : Int) * 7335793482598117009025662976) * (23474539144313974428882121523200 : Int) = (-6020434048512947346601488242187 : Int) * 7335793482598117009025662976 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) = N3.frac (-6020434048512947346601488242187) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (458487092662382313064103936 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-168661226942318831562196875 : Int) * 4694907828862794885776424304640 + (523004154193805053622116187727 : Int) * 458487092662382313064103936) * (4694907828862794885776424304640 : Int) = (-1204086809695539781574779812273 : Int) * 458487092662382313064103936 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) = N3.frac (-1204086809695539781574779812273) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G004082P04.g.lo = N3.frac (53703654693) (549755813888) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G004082P04.g.hi = N3.frac (53703654695) (549755813888) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G004082P04.l.lo = N3.frac (268156478755) (1099511627776) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G004082P04.l.hi = N3.frac (536312957513) (2199023255552) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G004082P04.a.lo = N3.frac (33430357615) (68719476736) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G004082P04.a.hi = N3.frac (267442860921) (549755813888) := by simp only [q11EdgeS005G004082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G004082PE.getD 4 dflt).g.lo = q11EdgeS005G004082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G004082PE.getD 4 dflt).g.lo = N3.frac (53703654693) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G004082PE.getD 4 dflt).g.hi = q11EdgeS005G004082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G004082PE.getD 4 dflt).g.hi = N3.frac (53703654695) (549755813888) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G004082PE.getD 4 dflt).l.lo = q11EdgeS005G004082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G004082PE.getD 4 dflt).l.lo = N3.frac (268156478755) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G004082PE.getD 4 dflt).l.hi = q11EdgeS005G004082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G004082PE.getD 4 dflt).l.hi = N3.frac (536312957513) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G004082PE.getD 4 dflt).a.lo = q11EdgeS005G004082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G004082PE.getD 4 dflt).a.lo = N3.frac (33430357615) (68719476736) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G004082PE.getD 4 dflt).a.hi = q11EdgeS005G004082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G004082PE.getD 4 dflt).a.hi = N3.frac (267442860921) (549755813888) := hBridge233.trans hBridge222
  have hInt235 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-134449338439650000 : Int) * (536312957513 : Int) * (14671586965196234018051325952 : Int) = (-4506682645889685510286903125 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) = N3.frac (-4506682645889685510286903125) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-134449338439650000 : Int) * (268156478755 : Int) * (7335793482598117009025662976 : Int) = (-2253341322932238129664734375 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) = N3.frac (-2253341322932238129664734375) (7335793482598117009025662976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (293431739303924680361026519040 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (4179285519829590411 : Int) * (33430357615 : Int) * (293431739303924680361026519040 : Int) = (27943001900618876259740965953 : Int) * 21349968978314768200 * 68719476736 := by decide +kernel
  have hBridge249 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo) = N3.frac (27943001900618876259740965953) (293431739303924680361026519040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (4179285519829590411 : Int) * (267442860921 : Int) * (11737269572156987214441060761600 : Int) = (1117720076028934335909468228531 : Int) * 21349968978314768200 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi) = N3.frac (1117720076028934335909468228531) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (293431739303924680361026519040 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (293431739303924680361026519040 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-4506682645889685510286903125 : Int) * 293431739303924680361026519040 + (27943001900618876259740965953 : Int) * 14671586965196234018051325952) * (293431739303924680361026519040 : Int) = (-62190651017174833945997096547 : Int) * 14671586965196234018051325952 * 293431739303924680361026519040 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) = N3.frac (-62190651017174833945997096547) (293431739303924680361026519040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-2253341322932238129664734375 : Int) * 11737269572156987214441060761600 + (1117720076028934335909468228531 : Int) * 7335793482598117009025662976) * (11737269572156987214441060761600 : Int) = (-2487626040662646671554106771469 : Int) * 7335793482598117009025662976 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) = N3.frac (-2487626040662646671554106771469) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G004082P05.g.lo = N3.frac (76899930789) (1099511627776) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G004082P05.g.hi = N3.frac (76899930805) (1099511627776) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G004082P05.l.lo = N3.frac (442253667675) (2199023255552) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G004082P05.l.hi = N3.frac (442253667731) (2199023255552) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G004082P05.a.lo = N3.frac (217694871081) (549755813888) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G004082P05.a.hi = N3.frac (108847435541) (274877906944) := by simp only [q11EdgeS005G004082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G004082PE.getD 5 dflt).g.lo = q11EdgeS005G004082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G004082PE.getD 5 dflt).g.lo = N3.frac (76899930789) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G004082PE.getD 5 dflt).g.hi = q11EdgeS005G004082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G004082PE.getD 5 dflt).g.hi = N3.frac (76899930805) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G004082PE.getD 5 dflt).l.lo = q11EdgeS005G004082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G004082PE.getD 5 dflt).l.lo = N3.frac (442253667675) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G004082PE.getD 5 dflt).l.hi = q11EdgeS005G004082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G004082PE.getD 5 dflt).l.hi = N3.frac (442253667731) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G004082PE.getD 5 dflt).a.lo = q11EdgeS005G004082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G004082PE.getD 5 dflt).a.lo = N3.frac (217694871081) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G004082PE.getD 5 dflt).a.hi = q11EdgeS005G004082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G004082PE.getD 5 dflt).a.hi = N3.frac (108847435541) (274877906944) := hBridge281.trans hBridge270
  have hInt283 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-134449338439650000 : Int) * (442253667731 : Int) * (14671586965196234018051325952 : Int) = (-3716294565558858568495884375 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) = N3.frac (-3716294565558858568495884375) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-134449338439650000 : Int) * (442253667675 : Int) * (14671586965196234018051325952 : Int) = (-3716294565088285883957109375 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) = N3.frac (-3716294565088285883957109375) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (4179285519829590411 : Int) * (217694871081 : Int) * (11737269572156987214441060761600 : Int) = (909809022449992753611678804291 : Int) * 21349968978314768200 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo) = N3.frac (909809022449992753611678804291) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (4179285519829590411 : Int) * (108847435541 : Int) * (5868634786078493607220530380800 : Int) = (454904511227086019565754197351 : Int) * 21349968978314768200 * 274877906944 := by decide +kernel
  have hBridge302 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi) = N3.frac (454904511227086019565754197351) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-3716294565558858568495884375 : Int) * 11737269572156987214441060761600 + (909809022449992753611678804291 : Int) * 14671586965196234018051325952) * (11737269572156987214441060761600 : Int) = (-2063226629997094101185028695709 : Int) * 14671586965196234018051325952 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) = N3.frac (-2063226629997094101185028695709) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-3716294565088285883957109375 : Int) * 5868634786078493607220530380800 + (454904511227086019565754197351 : Int) * 14671586965196234018051325952) * (5868634786078493607220530380800 : Int) = (-1031613314808228334017089552649 : Int) * 14671586965196234018051325952 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) = N3.frac (-1031613314808228334017089552649) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G004082P06.g.lo = N3.frac (6473659941) (137438953472) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G004082P06.g.hi = N3.frac (51789279683) (1099511627776) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G004082P06.l.lo = N3.frac (182169046077) (1099511627776) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G004082P06.l.hi = N3.frac (45542261629) (274877906944) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G004082P06.a.lo = N3.frac (327775360857) (1099511627776) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G004082P06.a.hi = N3.frac (327775360859) (1099511627776) := by simp only [q11EdgeS005G004082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G004082PE.getD 6 dflt).g.lo = q11EdgeS005G004082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G004082PE.getD 6 dflt).g.lo = N3.frac (6473659941) (137438953472) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G004082PE.getD 6 dflt).g.hi = q11EdgeS005G004082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G004082PE.getD 6 dflt).g.hi = N3.frac (51789279683) (1099511627776) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G004082PE.getD 6 dflt).l.lo = q11EdgeS005G004082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G004082PE.getD 6 dflt).l.lo = N3.frac (182169046077) (1099511627776) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G004082PE.getD 6 dflt).l.hi = q11EdgeS005G004082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G004082PE.getD 6 dflt).l.hi = N3.frac (45542261629) (274877906944) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G004082PE.getD 6 dflt).a.lo = q11EdgeS005G004082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G004082PE.getD 6 dflt).a.lo = N3.frac (327775360857) (1099511627776) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G004082PE.getD 6 dflt).a.hi = q11EdgeS005G004082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G004082PE.getD 6 dflt).a.hi = N3.frac (327775360859) (1099511627776) := hBridge329.trans hBridge318
  have hInt331 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-134449338439650000 : Int) * (45542261629 : Int) * (1833948370649529252256415744 : Int) = (-382695434191531682949365625 : Int) * 106749844891573841 * 274877906944 := by decide +kernel
  have hBridge335 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) = N3.frac (-382695434191531682949365625) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-134449338439650000 : Int) * (182169046077 : Int) * (7335793482598117009025662976 : Int) = (-1530781733077173008359565625 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge340 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) = N3.frac (-1530781733077173008359565625) (7335793482598117009025662976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (4179285519829590411 : Int) * (327775360857 : Int) * (23474539144313974428882121523200 : Int) = (1369866819386578826112031942227 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge345 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo) = N3.frac (1369866819386578826112031942227) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (4179285519829590411 : Int) * (327775360859 : Int) * (23474539144313974428882121523200 : Int) = (1369866819394937397151691123049 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge350 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi) = N3.frac (1369866819394937397151691123049) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-382695434191531682949365625 : Int) * 23474539144313974428882121523200 + (1369866819386578826112031942227 : Int) * 1833948370649529252256415744) * (23474539144313974428882121523200 : Int) = (-3528634738265026715639848057773 : Int) * 1833948370649529252256415744 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) = N3.frac (-3528634738265026715639848057773) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-1530781733077173008359565625 : Int) * 23474539144313974428882121523200 + (1369866819394937397151691123049 : Int) * 7335793482598117009025662976) * (23474539144313974428882121523200 : Int) = (-3528634726452016229598918876951 : Int) * 7335793482598117009025662976 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) = N3.frac (-3528634726452016229598918876951) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G004082P07.g.lo = N3.frac (30933056055) (1099511627776) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G004082P07.g.hi = N3.frac (15466528031) (549755813888) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G004082P07.l.lo = N3.frac (306783381607) (2199023255552) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G004082P07.l.hi = N3.frac (38347922705) (274877906944) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G004082P07.a.lo = N3.frac (106649445653) (549755813888) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G004082P07.a.hi = N3.frac (53324722827) (274877906944) := by simp only [q11EdgeS005G004082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G004082PE.getD 7 dflt).g.lo = q11EdgeS005G004082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G004082PE.getD 7 dflt).g.lo = N3.frac (30933056055) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G004082PE.getD 7 dflt).g.hi = q11EdgeS005G004082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G004082PE.getD 7 dflt).g.hi = N3.frac (15466528031) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G004082PE.getD 7 dflt).l.lo = q11EdgeS005G004082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G004082PE.getD 7 dflt).l.lo = N3.frac (306783381607) (2199023255552) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G004082PE.getD 7 dflt).l.hi = q11EdgeS005G004082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G004082PE.getD 7 dflt).l.hi = N3.frac (38347922705) (274877906944) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G004082PE.getD 7 dflt).a.lo = q11EdgeS005G004082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G004082PE.getD 7 dflt).a.lo = N3.frac (106649445653) (549755813888) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G004082PE.getD 7 dflt).a.hi = q11EdgeS005G004082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G004082PE.getD 7 dflt).a.hi = N3.frac (53324722827) (274877906944) := hBridge377.trans hBridge366
  have hInt379 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-134449338439650000 : Int) * (38347922705 : Int) * (1833948370649529252256415744 : Int) = (-322240802388880219203328125 : Int) * 106749844891573841 * 274877906944 := by decide +kernel
  have hBridge383 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) = N3.frac (-322240802388880219203328125) (1833948370649529252256415744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-134449338439650000 : Int) * (306783381607 : Int) * (14671586965196234018051325952 : Int) = (-2577926418833739993094846875 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge388 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) = N3.frac (-2577926418833739993094846875) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (4179285519829590411 : Int) * (106649445653 : Int) * (11737269572156987214441060761600 : Int) = (445718483915435756359194433383 : Int) * 21349968978314768200 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo) = N3.frac (445718483915435756359194433383) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (4179285519829590411 : Int) * (53324722827 : Int) * (5868634786078493607220530380800 : Int) = (222859241959807520939512011897 : Int) * 21349968978314768200 * 274877906944 := by decide +kernel
  have hBridge398 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi) = N3.frac (222859241959807520939512011897) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (1833948370649529252256415744 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-322240802388880219203328125 : Int) * 11737269572156987214441060761600 + (445718483915435756359194433383 : Int) * 1833948370649529252256415744) * (11737269572156987214441060761600 : Int) = (-1616622651373397646542105566617 : Int) * 1833948370649529252256415744 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) = N3.frac (-1616622651373397646542105566617) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-2577926418833739993094846875 : Int) * 5868634786078493607220530380800 + (222859241959807520939512011897 : Int) * 14671586965196234018051325952) * (5868634786078493607220530380800 : Int) = (-808311325573688476298426738103 : Int) * 14671586965196234018051325952 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) = N3.frac (-808311325573688476298426738103) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G004082P08.g.lo = N3.frac (12941432417) (1099511627776) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G004082P08.g.hi = N3.frac (12941432421) (1099511627776) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G004082P08.l.lo = N3.frac (273181457387) (2199023255552) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G004082P08.l.hi = N3.frac (68295364349) (549755813888) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G004082P08.a.lo = N3.frac (46979274023) (549755813888) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G004082P08.a.hi = N3.frac (5872409253) (68719476736) := by simp only [q11EdgeS005G004082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G004082PE.getD 8 dflt).g.lo = q11EdgeS005G004082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G004082PE.getD 8 dflt).g.lo = N3.frac (12941432417) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G004082PE.getD 8 dflt).g.hi = q11EdgeS005G004082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G004082PE.getD 8 dflt).g.hi = N3.frac (12941432421) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G004082PE.getD 8 dflt).l.lo = q11EdgeS005G004082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G004082PE.getD 8 dflt).l.lo = N3.frac (273181457387) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G004082PE.getD 8 dflt).l.hi = q11EdgeS005G004082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G004082PE.getD 8 dflt).l.hi = N3.frac (68295364349) (549755813888) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G004082PE.getD 8 dflt).a.lo = q11EdgeS005G004082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G004082PE.getD 8 dflt).a.lo = N3.frac (46979274023) (549755813888) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G004082PE.getD 8 dflt).a.hi = q11EdgeS005G004082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G004082PE.getD 8 dflt).a.hi = N3.frac (5872409253) (68719476736) := hBridge425.trans hBridge414
  have hInt427 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-134449338439650000 : Int) * (68295364349 : Int) * (3667896741299058504512831488 : Int) = (-573891659701119243627365625 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge431 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) = N3.frac (-573891659701119243627365625) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-134449338439650000 : Int) * (273181457387 : Int) * (14671586965196234018051325952 : Int) = (-2295566638728849221637159375 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) = N3.frac (-2295566638728849221637159375) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (4179285519829590411 : Int) * (46979274023 : Int) * (11737269572156987214441060761600 : Int) = (196339799656430328182222193453 : Int) * 21349968978314768200 * 549755813888 := by decide +kernel
  have hBridge441 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo) = N3.frac (196339799656430328182222193453) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1467158696519623401805132595200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (4179285519829590411 : Int) * (5872409253 : Int) * (1467158696519623401805132595200 : Int) = (24542474957576201712756472983 : Int) * 21349968978314768200 * 68719476736 := by decide +kernel
  have hBridge446 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi) = N3.frac (24542474957576201712756472983) (1467158696519623401805132595200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-573891659701119243627365625 : Int) * 11737269572156987214441060761600 + (196339799656430328182222193453 : Int) * 3667896741299058504512831488) * (11737269572156987214441060761600 : Int) = (-1640113511387151251425347806547 : Int) * 3667896741299058504512831488 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo)) = N3.frac (-1640113511387151251425347806547) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1467158696519623401805132595200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1467158696519623401805132595200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-2295566638728849221637159375 : Int) * 1467158696519623401805132595200 + (24542474957576201712756472983 : Int) * 14671586965196234018051325952) * (1467158696519623401805132595200 : Int) = (-205014188915308720450959464517 : Int) * 14671586965196234018051325952 * 1467158696519623401805132595200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi)) = N3.frac (-205014188915308720450959464517) (1467158696519623401805132595200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G004082F00.g.lo = N3.frac (805137553709) (1099511627776) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G004082F00.g.hi = N3.frac (402568776857) (549755813888) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G004082F00.l.lo = N3.frac (1697528993697) (2199023255552) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G004082F00.l.hi = N3.frac (1697528993699) (2199023255552) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G004082F00.a.lo = N3.frac (562064159161) (549755813888) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G004082F00.a.hi = N3.frac (281032079581) (274877906944) := by simp only [q11EdgeS005G004082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G004082FE.getD 0 dflt).g.lo = q11EdgeS005G004082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G004082FE.getD 0 dflt).g.lo = N3.frac (805137553709) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G004082FE.getD 0 dflt).g.hi = q11EdgeS005G004082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G004082FE.getD 0 dflt).g.hi = N3.frac (402568776857) (549755813888) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G004082FE.getD 0 dflt).l.lo = q11EdgeS005G004082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G004082FE.getD 0 dflt).l.lo = N3.frac (1697528993697) (2199023255552) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G004082FE.getD 0 dflt).l.hi = q11EdgeS005G004082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G004082FE.getD 0 dflt).l.hi = N3.frac (1697528993699) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G004082FE.getD 0 dflt).a.lo = q11EdgeS005G004082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G004082FE.getD 0 dflt).a.lo = N3.frac (562064159161) (549755813888) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G004082FE.getD 0 dflt).a.hi = q11EdgeS005G004082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G004082FE.getD 0 dflt).a.hi = N3.frac (281032079581) (274877906944) := hBridge473.trans hBridge462
  have hInt475 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-134449338439650000 : Int) * (1697528993699 : Int) * (14671586965196234018051325952 : Int) = (-14264478136559708958860334375 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) = N3.frac (-14264478136559708958860334375) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-134449338439650000 : Int) * (1697528993697 : Int) * (14671586965196234018051325952 : Int) = (-14264478136542902791555378125 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge484 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) = N3.frac (-14264478136542902791555378125) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (4179285519829590411 : Int) * (562064159161 : Int) * (11737269572156987214441060761600 : Int) = (2349026601596761526365743405171 : Int) * 21349968978314768200 * 549755813888 := by decide +kernel
  have hBridge489 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo) = N3.frac (2349026601596761526365743405171) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (4179285519829590411 : Int) * (281032079581 : Int) * (5868634786078493607220530380800 : Int) = (1174513300800470405942786497791 : Int) * 21349968978314768200 * 274877906944 := by decide +kernel
  have hBridge494 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi) = N3.frac (1174513300800470405942786497791) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-14264478136559708958860334375 : Int) * 11737269572156987214441060761600 + (2349026601596761526365743405171 : Int) * 14671586965196234018051325952) * (11737269572156987214441060761600 : Int) = (-9062555907651005640722524094829 : Int) * 14671586965196234018051325952 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) = N3.frac (-9062555907651005640722524094829) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-14264478136542902791555378125 : Int) * 5868634786078493607220530380800 + (1174513300800470405942786497791 : Int) * 14671586965196234018051325952) * (5868634786078493607220530380800 : Int) = (-4531277953816690710679364752209 : Int) * 14671586965196234018051325952 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) = N3.frac (-4531277953816690710679364752209) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G004082F01.g.lo = N3.frac (926554239393) (549755813888) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G004082F01.g.hi = N3.frac (231638559849) (137438953472) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G004082F01.l.lo = N3.frac (615220899217) (549755813888) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G004082F01.l.hi = N3.frac (1230441798435) (1099511627776) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G004082F01.a.lo = N3.frac (1312242749415) (1099511627776) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G004082F01.a.hi = N3.frac (1312242749417) (1099511627776) := by simp only [q11EdgeS005G004082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G004082FE.getD 1 dflt).g.lo = q11EdgeS005G004082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G004082FE.getD 1 dflt).g.lo = N3.frac (926554239393) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G004082FE.getD 1 dflt).g.hi = q11EdgeS005G004082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G004082FE.getD 1 dflt).g.hi = N3.frac (231638559849) (137438953472) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G004082FE.getD 1 dflt).l.lo = q11EdgeS005G004082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G004082FE.getD 1 dflt).l.lo = N3.frac (615220899217) (549755813888) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G004082FE.getD 1 dflt).l.hi = q11EdgeS005G004082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G004082FE.getD 1 dflt).l.hi = N3.frac (1230441798435) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G004082FE.getD 1 dflt).a.lo = q11EdgeS005G004082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G004082FE.getD 1 dflt).a.lo = N3.frac (1312242749415) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G004082FE.getD 1 dflt).a.hi = q11EdgeS005G004082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G004082FE.getD 1 dflt).a.hi = N3.frac (1312242749417) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-134449338439650000 : Int) * (1230441798435 : Int) * (7335793482598117009025662976 : Int) = (-10339505361754932669496734375 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) = N3.frac (-10339505361754932669496734375) (7335793482598117009025662976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-134449338439650000 : Int) * (615220899217 : Int) * (3667896741299058504512831488 : Int) = (-5169752680873264792922128125 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge532 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) = N3.frac (-5169752680873264792922128125) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (4179285519829590411 : Int) * (1312242749415 : Int) * (4694907828862794885776424304640 : Int) = (1096847424226295844640791971913 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo) = N3.frac (1096847424226295844640791971913) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (4179285519829590411 : Int) * (1312242749417 : Int) * (23474539144313974428882121523200 : Int) = (5484237121139837794243619040387 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi) = N3.frac (5484237121139837794243619040387) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-10339505361754932669496734375 : Int) * 4694907828862794885776424304640 + (1096847424226295844640791971913 : Int) * 7335793482598117009025662976) * (4694907828862794885776424304640 : Int) = (-5520436007296861063837118028087 : Int) * 7335793482598117009025662976 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) = N3.frac (-5520436007296861063837118028087) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-5169752680873264792922128125 : Int) * 23474539144313974428882121523200 + (5484237121139837794243619040387 : Int) * 3667896741299058504512831488) * (23474539144313974428882121523200 : Int) = (-27602180036449056880458000959613 : Int) * 3667896741299058504512831488 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) = N3.frac (-27602180036449056880458000959613) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G004082F02.g.lo = N3.frac (1618755823245) (549755813888) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G004082F02.g.hi = N3.frac (3237511646497) (1099511627776) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G004082F02.l.lo = N3.frac (1526624474185) (1099511627776) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G004082F02.l.hi = N3.frac (763312237093) (549755813888) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G004082F02.a.lo = N3.frac (1413439766779) (1099511627776) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G004082F02.a.hi = N3.frac (1413439766781) (1099511627776) := by simp only [q11EdgeS005G004082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G004082FE.getD 2 dflt).g.lo = q11EdgeS005G004082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G004082FE.getD 2 dflt).g.lo = N3.frac (1618755823245) (549755813888) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G004082FE.getD 2 dflt).g.hi = q11EdgeS005G004082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G004082FE.getD 2 dflt).g.hi = N3.frac (3237511646497) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G004082FE.getD 2 dflt).l.lo = q11EdgeS005G004082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G004082FE.getD 2 dflt).l.lo = N3.frac (1526624474185) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G004082FE.getD 2 dflt).l.hi = q11EdgeS005G004082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G004082FE.getD 2 dflt).l.hi = N3.frac (763312237093) (549755813888) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G004082FE.getD 2 dflt).a.lo = q11EdgeS005G004082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G004082FE.getD 2 dflt).a.lo = N3.frac (1413439766779) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G004082FE.getD 2 dflt).a.hi = q11EdgeS005G004082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G004082FE.getD 2 dflt).a.hi = N3.frac (1413439766781) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-134449338439650000 : Int) * (763312237093 : Int) * (3667896741299058504512831488 : Int) = (-6414176581252694966996090625 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge575 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) = N3.frac (-6414176581252694966996090625) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-134449338439650000 : Int) * (1526624474185 : Int) * (7335793482598117009025662976 : Int) = (-12828353162496986850339703125 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) = N3.frac (-12828353162496986850339703125) (7335793482598117009025662976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (4179285519829590411 : Int) * (1413439766779 : Int) * (23474539144313974428882121523200 : Int) = (5907168350450788050346934756169 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo) = N3.frac (5907168350450788050346934756169) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (4179285519829590411 : Int) * (1413439766781 : Int) * (23474539144313974428882121523200 : Int) = (5907168350459146621386593936991 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi) = N3.frac (5907168350459146621386593936991) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-6414176581252694966996090625 : Int) * 23474539144313974428882121523200 + (5907168350450788050346934756169 : Int) * 3667896741299058504512831488) * (23474539144313974428882121523200 : Int) = (-35143561769566459738428045243831 : Int) * 3667896741299058504512831488 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) = N3.frac (-35143561769566459738428045243831) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-12828353162496986850339703125 : Int) * 23474539144313974428882121523200 + (5907168350459146621386593936991 : Int) * 7335793482598117009025662976) * (23474539144313974428882121523200 : Int) = (-35143561769531211299700456063009 : Int) * 7335793482598117009025662976 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) = N3.frac (-35143561769531211299700456063009) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G004082F03.g.lo = N3.frac (610873409197) (137438953472) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G004082F03.g.hi = N3.frac (4886987273611) (1099511627776) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G004082F03.l.lo = N3.frac (882175484283) (549755813888) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G004082F03.l.hi = N3.frac (3528701937145) (2199023255552) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G004082F03.a.lo = N3.frac (1475655205499) (1099511627776) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G004082F03.a.hi = N3.frac (1475655205501) (1099511627776) := by simp only [q11EdgeS005G004082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G004082FE.getD 3 dflt).g.lo = q11EdgeS005G004082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G004082FE.getD 3 dflt).g.lo = N3.frac (610873409197) (137438953472) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G004082FE.getD 3 dflt).g.hi = q11EdgeS005G004082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G004082FE.getD 3 dflt).g.hi = N3.frac (4886987273611) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G004082FE.getD 3 dflt).l.lo = q11EdgeS005G004082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G004082FE.getD 3 dflt).l.lo = N3.frac (882175484283) (549755813888) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G004082FE.getD 3 dflt).l.hi = q11EdgeS005G004082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G004082FE.getD 3 dflt).l.hi = N3.frac (3528701937145) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G004082FE.getD 3 dflt).a.lo = q11EdgeS005G004082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G004082FE.getD 3 dflt).a.lo = N3.frac (1475655205499) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G004082FE.getD 3 dflt).a.hi = q11EdgeS005G004082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G004082FE.getD 3 dflt).a.hi = N3.frac (1475655205501) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-134449338439650000 : Int) * (3528701937145 : Int) * (14671586965196234018051325952 : Int) = (-29651977562491041667237453125 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) = N3.frac (-29651977562491041667237453125) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-134449338439650000 : Int) * (882175484283 : Int) * (3667896741299058504512831488 : Int) = (-7412994390595450394938809375 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge628 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) = N3.frac (-7412994390595450394938809375) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (4179285519829590411 : Int) * (1475655205499 : Int) * (23474539144313974428882121523200 : Int) = (6167184432603129277405204870089 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo) = N3.frac (6167184432603129277405204870089) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (4179285519829590411 : Int) * (1475655205501 : Int) * (23474539144313974428882121523200 : Int) = (6167184432611487848444864050911 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi) = N3.frac (6167184432611487848444864050911) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-29651977562491041667237453125 : Int) * 23474539144313974428882121523200 + (6167184432603129277405204870089 : Int) * 14671586965196234018051325952) * (23474539144313974428882121523200 : Int) = (-41275979667382537390174720129911 : Int) * 14671586965196234018051325952 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)) = N3.frac (-41275979667382537390174720129911) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-7412994390595450394938809375 : Int) * 23474539144313974428882121523200 + (6167184432611487848444864050911 : Int) * 3667896741299058504512831488) * (23474539144313974428882121523200 : Int) = (-41275979667199394679163515949089 : Int) * 3667896741299058504512831488 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)) = N3.frac (-41275979667199394679163515949089) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G004082F04.g.lo = N3.frac (211025758381) (34359738368) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G004082F04.g.hi = N3.frac (6752824268201) (1099511627776) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G004082F04.l.lo = N3.frac (3923376371989) (2199023255552) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G004082F04.l.hi = N3.frac (3923376371991) (2199023255552) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G004082F04.a.lo = N3.frac (1517527445235) (1099511627776) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G004082F04.a.hi = N3.frac (1517527445237) (1099511627776) := by simp only [q11EdgeS005G004082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G004082FE.getD 4 dflt).g.lo = q11EdgeS005G004082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G004082FE.getD 4 dflt).g.lo = N3.frac (211025758381) (34359738368) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G004082FE.getD 4 dflt).g.hi = q11EdgeS005G004082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G004082FE.getD 4 dflt).g.hi = N3.frac (6752824268201) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G004082FE.getD 4 dflt).l.lo = q11EdgeS005G004082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G004082FE.getD 4 dflt).l.lo = N3.frac (3923376371989) (2199023255552) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G004082FE.getD 4 dflt).l.hi = q11EdgeS005G004082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G004082FE.getD 4 dflt).l.hi = N3.frac (3923376371991) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G004082FE.getD 4 dflt).a.lo = q11EdgeS005G004082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G004082FE.getD 4 dflt).a.lo = N3.frac (1517527445235) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G004082FE.getD 4 dflt).a.hi = q11EdgeS005G004082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G004082FE.getD 4 dflt).a.hi = N3.frac (1517527445237) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-134449338439650000 : Int) * (3923376371991 : Int) * (14671586965196234018051325952 : Int) = (-32968459853996507118990196875 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.hi) = N3.frac (-32968459853996507118990196875) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-134449338439650000 : Int) * (3923376371989 : Int) * (14671586965196234018051325952 : Int) = (-32968459853979700951685240625 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge676 : (q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.lo) = N3.frac (-32968459853979700951685240625) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (4179285519829590411 : Int) * (1517527445235 : Int) * (4694907828862794885776424304640 : Int) = (1268436095562925453792256728317 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.lo) = N3.frac (1268436095562925453792256728317) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (4179285519829590411 : Int) * (1517527445237 : Int) * (23474539144313974428882121523200 : Int) = (6342180477822985840000942822407 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.hi) = N3.frac (6342180477822985840000942822407) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-32968459853996507118990196875 : Int) * 4694907828862794885776424304640 + (1268436095562925453792256728317 : Int) * 14671586965196234018051325952) * (4694907828862794885776424304640 : Int) = (-9281471057715956824284606271683 : Int) * 14671586965196234018051325952 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.lo)) = N3.frac (-9281471057715956824284606271683) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-32968459853979700951685240625 : Int) * 23474539144313974428882121523200 + (6342180477822985840000942822407 : Int) * 14671586965196234018051325952) * (23474539144313974428882121523200 : Int) = (-46407355288544535682695442177593 : Int) * 14671586965196234018051325952 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.hi)) = N3.frac (-46407355288544535682695442177593) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G004082E0.g.lo = N3.frac (109271368355) (274877906944) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G004082E0.g.hi = N3.frac (218542736717) (549755813888) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G004082E0.l.lo = N3.frac (1239065461349) (2199023255552) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G004082E0.l.hi = N3.frac (309766365341) (549755813888) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G004082E0.a.lo = N3.frac (480189404395) (549755813888) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G004082E0.a.hi = N3.frac (120047351099) (137438953472) := by simp only [q11EdgeS005G004082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-134449338439650000 : Int) * (309766365341 : Int) * (3667896741299058504512831488 : Int) = (-2602992680684523548760665625 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge707 : (q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) = N3.frac (-2602992680684523548760665625) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-134449338439650000 : Int) * (1239065461349 : Int) * (14671586965196234018051325952 : Int) = (-10411970722612047940255490625 : Int) * 106749844891573841 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) = N3.frac (-10411970722612047940255490625) (14671586965196234018051325952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (2347453914431397442888212152320 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (4179285519829590411 : Int) * (480189404395 : Int) * (2347453914431397442888212152320 : Int) = (401369724912723796270978651269 : Int) * 21349968978314768200 * 549755813888 := by decide +kernel
  have hBridge717 : (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo) = N3.frac (401369724912723796270978651269) (2347453914431397442888212152320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (2934317393039246803610265190400 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (4179285519829590411 : Int) * (120047351099 : Int) * (2934317393039246803610265190400 : Int) = (501712156141949566718680711689 : Int) * 21349968978314768200 * 137438953472 := by decide +kernel
  have hBridge722 : (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi) = N3.frac (501712156141949566718680711689) (2934317393039246803610265190400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (2347453914431397442888212152320 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (2347453914431397442888212152320 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-2602992680684523548760665625 : Int) * 2347453914431397442888212152320 + (401369724912723796270978651269 : Int) * 3667896741299058504512831488) * (2347453914431397442888212152320 : Int) = (-1264545590725371274935847348731 : Int) * 3667896741299058504512831488 * 2347453914431397442888212152320 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)) = N3.frac (-1264545590725371274935847348731) (2347453914431397442888212152320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (14671586965196234018051325952 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (2934317393039246803610265190400 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (2934317393039246803610265190400 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-10411970722612047940255490625 : Int) * 2934317393039246803610265190400 + (501712156141949566718680711689 : Int) * 14671586965196234018051325952) * (2934317393039246803610265190400 : Int) = (-1580681988380460021332417413311 : Int) * 14671586965196234018051325952 * 2934317393039246803610265190400 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)) = N3.frac (-1580681988380460021332417413311) (2934317393039246803610265190400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G004082E2.g.lo = N3.frac (-123275827213) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G004082E2.g.hi = N3.frac (-123275827209) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G004082E2.l.lo = N3.frac (291581722745) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G004082E2.l.hi = N3.frac (145790861373) (549755813888) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G004082E2.a.lo = N3.frac (-577182588399) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G004082E2.a.hi = N3.frac (-577182588397) (1099511627776) := by simp only [q11EdgeS005G004082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-134449338439650000 : Int) * (145790861373 : Int) * (3667896741299058504512831488 : Int) = (-1225092803884160829789965625 : Int) * 106749844891573841 * 549755813888 := by decide +kernel
  have hBridge743 : (q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) = N3.frac (-1225092803884160829789965625) (3667896741299058504512831488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-134449338439650000 : Int) * (291581722745 : Int) * (7335793482598117009025662976 : Int) = (-2450185607759918575927453125 : Int) * 106749844891573841 * 1099511627776 := by decide +kernel
  have hBridge748 : (q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) = N3.frac (-2450185607759918575927453125) (7335793482598117009025662976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (4179285519829590411 : Int) * (-577182588399 : Int) * (23474539144313974428882121523200 : Int) = (-2412210833993703234812970241989 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo) = N3.frac (-2412210833993703234812970241989) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (21349968978314768200 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (4179285519829590411 : Int) * (-577182588397 : Int) * (23474539144313974428882121523200 : Int) = (-2412210833985344663773311061167 : Int) * 21349968978314768200 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi) = N3.frac (-2412210833985344663773311061167) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (3667896741299058504512831488 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-1225092803884160829789965625 : Int) * 23474539144313974428882121523200 + (-2412210833993703234812970241989 : Int) * 3667896741299058504512831488) * (23474539144313974428882121523200 : Int) = (-10252804778852332545468750241989 : Int) * 3667896741299058504512831488 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo)) = N3.frac (-10252804778852332545468750241989) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (7335793482598117009025662976 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-2450185607759918575927453125 : Int) * 23474539144313974428882121523200 + (-2412210833985344663773311061167 : Int) * 7335793482598117009025662976) * (23474539144313974428882121523200 : Int) = (-10252804778817084106741161061167 : Int) * 7335793482598117009025662976 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi)) = N3.frac (-10252804778817084106741161061167) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (733579348259811700902566297600 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-307962509281555605188038249221 : Int) * 23474539144313974428882121523200 - (-8500877230972264642004889201483 : Int) * 733579348259811700902566297600) * (23474539144313974428882121523200 : Int) = (-1353923066037514724012334773589 : Int) * 733579348259811700902566297600 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))) = N3.frac (-1353923066037514724012334773589) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (469490782886279488577642430464 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-197096005939221719868913395885 : Int) * 4694907828862794885776424304640 - (-1700175446201502616146495676461 : Int) * 469490782886279488577642430464) * (4694907828862794885776424304640 : Int) = (-270784613190714582542638282389 : Int) * 469490782886279488577642430464 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))) = N3.frac (-270784613190714582542638282389) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-1353923066037514724012334773589 : Int) * (733579348259811700902566297600000000000000 : Int) = (-3159153820754201022695447805041 : Int) * 93750000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)))) = N3.frac (-3159153820754201022695447805041) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (146715869651962340180513259520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-270784613190714582542638282389 : Int) * (146715869651962340180513259520000000000000 : Int) = (-631830764111667359266155992241 : Int) * 93750000000 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)))) = N3.frac (-631830764111667359266155992241) (146715869651962340180513259520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 733579348259811700902566297600000000000000 + (-3159153820754201022695447805041 : Int) * 1) * (733579348259811700902566297600000000000000 : Int) = (-3159153820754201022695447805041 : Int) * 1 * 733579348259811700902566297600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) = N3.frac (-3159153820754201022695447805041) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (146715869651962340180513259520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (146715869651962340180513259520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 146715869651962340180513259520000000000000 + (-631830764111667359266155992241 : Int) * 1) * (146715869651962340180513259520000000000000 : Int) = (-631830764111667359266155992241 : Int) * 1 * 146715869651962340180513259520000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) = N3.frac (-631830764111667359266155992241) (146715869651962340180513259520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-1700175446201502616146495676461 : Int) * 11737269572156987214441060761600 - (-3605272260910153531655272779603 : Int) * 4694907828862794885776424304640) * (23474539144313974428882121523200 : Int) = (-1290332709187206017421932823099 : Int) * 4694907828862794885776424304640 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))) = N3.frac (-1290332709187206017421932823099) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-8500877230972264642004889201483 : Int) * 5868634786078493607220530380800 - (-1802636130463888875509533685007 : Int) * 23474539144313974428882121523200) * (4694907828862794885776424304640 : Int) = (-258066541823341827993350892291 : Int) * 23474539144313974428882121523200 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))) = N3.frac (-258066541823341827993350892291) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-1290332709187206017421932823099 : Int) * (1 : Int) = (0 : Int) * 1 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-258066541823341827993350892291 : Int) * (1 : Int) = (0 : Int) * 1 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-3159153820754201022695447805041 : Int) * 1 + (0 : Int) * 733579348259811700902566297600000000000000) * (733579348259811700902566297600000000000000 : Int) = (-3159153820754201022695447805041 : Int) * 733579348259811700902566297600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) = N3.frac (-3159153820754201022695447805041) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (146715869651962340180513259520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (146715869651962340180513259520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-631830764111667359266155992241 : Int) * 1 + (0 : Int) * 146715869651962340180513259520000000000000) * (146715869651962340180513259520000000000000 : Int) = (-631830764111667359266155992241 : Int) * 146715869651962340180513259520000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) = N3.frac (-631830764111667359266155992241) (146715869651962340180513259520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-1802636130463888875509533685007 : Int) * 4694907828862794885776424304640 - (-1204086809695539781574779812273 : Int) * 5868634786078493607220530380800) * (23474539144313974428882121523200 : Int) = (-1190110473377856594164235678663 : Int) * 5868634786078493607220530380800 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))) = N3.frac (-1190110473377856594164235678663) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-3605272260910153531655272779603 : Int) * 23474539144313974428882121523200 - (-6020434048512947346601488242187 : Int) * 11737269572156987214441060761600) * (23474539144313974428882121523200 : Int) = (-1190110473307359716709057317019 : Int) * 11737269572156987214441060761600 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))) = N3.frac (-1190110473307359716709057317019) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (117372695721569872144410607616000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-1190110473377856594164235678663 : Int) * (117372695721569872144410607616000000000000 : Int) = (-1709040790706644675018742345404589659913 : Int) * 15000000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)))) = N3.frac (-1709040790706644675018742345404589659913) (117372695721569872144410607616000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (117372695721569872144410607616000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-1190110473307359716709057317019 : Int) * (117372695721569872144410607616000000000000 : Int) = (-1709040790605408662158199469728319073269 : Int) * 15000000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)))) = N3.frac (-1709040790605408662158199469728319073269) (117372695721569872144410607616000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (117372695721569872144410607616000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-3159153820754201022695447805041 : Int) * 117372695721569872144410607616000000000000 + (-1709040790706644675018742345404589659913 : Int) * 733579348259811700902566297600000000000000) * (2934317393039246803610265190400000000000000 : Int) = (-42726019780302732158485362725896532717989 : Int) * 733579348259811700902566297600000000000000 * 117372695721569872144410607616000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) = N3.frac (-42726019780302732158485362725896532717989) (2934317393039246803610265190400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (146715869651962340180513259520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (117372695721569872144410607616000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (586863478607849360722053038080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-631830764111667359266155992241 : Int) * 117372695721569872144410607616000000000000 + (-1709040790605408662158199469728319073269 : Int) * 146715869651962340180513259520000000000000) * (586863478607849360722053038080000000000000 : Int) = (-8545203955554366367237666785706219335309 : Int) * 146715869651962340180513259520000000000000 * 117372695721569872144410607616000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) = N3.frac (-8545203955554366367237666785706219335309) (586863478607849360722053038080000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-6020434048512947346601488242187 : Int) * 11737269572156987214441060761600 - (-2487626040662646671554106771469 : Int) * 23474539144313974428882121523200) * (23474539144313974428882121523200 : Int) = (-1045181967187654003493274699249 : Int) * 23474539144313974428882121523200 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))) = N3.frac (-1045181967187654003493274699249) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (293431739303924680361026519040 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-1204086809695539781574779812273 : Int) * 293431739303924680361026519040 - (-62190651017174833945997096547 : Int) * 4694907828862794885776424304640) * (4694907828862794885776424304640 : Int) = (-209036393420742438438826267521 : Int) * 4694907828862794885776424304640 * 293431739303924680361026519040 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))) = N3.frac (-209036393420742438438826267521) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-1045181967187654003493274699249 : Int) * (2934317393039246803610265190400000000000000 : Int) = (-72096350571710265205600069644880275422907 : Int) * 375000000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)))) = N3.frac (-72096350571710265205600069644880275422907) (2934317393039246803610265190400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (586863478607849360722053038080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-209036393420742438438826267521 : Int) * (586863478607849360722053038080000000000000 : Int) = (-14419270113183996655717256570462387444203 : Int) * 375000000000 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)))) = N3.frac (-14419270113183996655717256570462387444203) (586863478607849360722053038080000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (91697418532476462612820787200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-42726019780302732158485362725896532717989 : Int) * 2934317393039246803610265190400000000000000 + (-72096350571710265205600069644880275422907 : Int) * 2934317393039246803610265190400000000000000) * (91697418532476462612820787200000000000000 : Int) = (-3588199073500406167627669761586775254403 : Int) * 2934317393039246803610265190400000000000000 * 2934317393039246803610265190400000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) = N3.frac (-3588199073500406167627669761586775254403) (91697418532476462612820787200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (586863478607849360722053038080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (586863478607849360722053038080000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (73357934825981170090256629760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-8545203955554366367237666785706219335309 : Int) * 586863478607849360722053038080000000000000 + (-14419270113183996655717256570462387444203 : Int) * 586863478607849360722053038080000000000000) * (73357934825981170090256629760000000000000 : Int) = (-2870559258592295377869365419521075847439 : Int) * 586863478607849360722053038080000000000000 * 586863478607849360722053038080000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) = N3.frac (-2870559258592295377869365419521075847439) (73357934825981170090256629760000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (293431739303924680361026519040 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-62190651017174833945997096547 : Int) * 5868634786078493607220530380800 - (-1031613314808228334017089552649 : Int) * 293431739303924680361026519040) * (5868634786078493607220530380800 : Int) = (-212199705535268344902852378291 : Int) * 293431739303924680361026519040 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))) = N3.frac (-212199705535268344902852378291) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (146715869651962340180513259520 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-2487626040662646671554106771469 : Int) * 11737269572156987214441060761600 - (-2063226629997094101185028695709 : Int) * 11737269572156987214441060761600) * (146715869651962340180513259520 : Int) = (-5304992633319407129613475947 : Int) * 11737269572156987214441060761600 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))) = N3.frac (-5304992633319407129613475947) (146715869651962340180513259520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (14671586965196234018051325952000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-212199705535268344902852378291 : Int) * (14671586965196234018051325952000000000000 : Int) = (-369021217988069305216804159326328594189 : Int) * 7500000000 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)))) = N3.frac (-369021217988069305216804159326328594189) (14671586965196234018051325952000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (146715869651962340180513259520 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (366789674129905850451283148800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-5304992633319407129613475947 : Int) * (366789674129905850451283148800000000000 : Int) = (-9225530440898248864776343140160656213 : Int) * 7500000000 * 146715869651962340180513259520 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)))) = N3.frac (-9225530440898248864776343140160656213) (366789674129905850451283148800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (91697418532476462612820787200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (14671586965196234018051325952000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-3588199073500406167627669761586775254403 : Int) * 14671586965196234018051325952000000000000 + (-369021217988069305216804159326328594189 : Int) * 91697418532476462612820787200000000000000) * (366789674129905850451283148800000000000000 : Int) = (-23578326743703357300930783029505315872337 : Int) * 91697418532476462612820787200000000000000 * 14671586965196234018051325952000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) = N3.frac (-23578326743703357300930783029505315872337) (366789674129905850451283148800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (73357934825981170090256629760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (366789674129905850451283148800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (73357934825981170090256629760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-2870559258592295377869365419521075847439 : Int) * 366789674129905850451283148800000000000 + (-9225530440898248864776343140160656213 : Int) * 73357934825981170090256629760000000000000) * (73357934825981170090256629760000000000000 : Int) = (-4715665346771945150824634047553207090039 : Int) * 73357934825981170090256629760000000000000 * 366789674129905850451283148800000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) = N3.frac (-4715665346771945150824634047553207090039) (73357934825981170090256629760000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-2063226629997094101185028695709 : Int) * 23474539144313974428882121523200 - (-3528634726452016229598918876951 : Int) * 11737269572156987214441060761600) * (23474539144313974428882121523200 : Int) = (-597818533542171972771138514467 : Int) * 11737269572156987214441060761600 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))) = N3.frac (-597818533542171972771138514467) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-1031613314808228334017089552649 : Int) * 23474539144313974428882121523200 - (-3528634738265026715639848057773 : Int) * 5868634786078493607220530380800) * (23474539144313974428882121523200 : Int) = (-597818520967886620428510152823 : Int) * 5868634786078493607220530380800 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))) = N3.frac (-597818520967886620428510152823) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-597818533542171972771138514467 : Int) * (733579348259811700902566297600000000000000 : Int) = (-16024466314831290463954854203974176849659 : Int) * 93750000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)))) = N3.frac (-16024466314831290463954854203974176849659) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-597818520967886620428510152823 : Int) * (733579348259811700902566297600000000000000 : Int) = (-16024465977778822605868977087421580690671 : Int) * 93750000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)))) = N3.frac (-16024465977778822605868977087421580690671) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-23578326743703357300930783029505315872337 : Int) * 733579348259811700902566297600000000000000 + (-16024466314831290463954854203974176849659 : Int) * 366789674129905850451283148800000000000000) * (733579348259811700902566297600000000000000 : Int) = (-63181119802238005065816420262984808594333 : Int) * 366789674129905850451283148800000000000000 * 733579348259811700902566297600000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))))) = N3.frac (-63181119802238005065816420262984808594333) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (73357934825981170090256629760000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-4715665346771945150824634047553207090039 : Int) * 733579348259811700902566297600000000000000 + (-16024465977778822605868977087421580690671 : Int) * 73357934825981170090256629760000000000000) * (733579348259811700902566297600000000000000 : Int) = (-63181119445498274114115317562953651591061 : Int) * 73357934825981170090256629760000000000000 * 733579348259811700902566297600000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))))) = N3.frac (-63181119445498274114115317562953651591061) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-3528634738265026715639848057773 : Int) * 5868634786078493607220530380800 - (-808311325573688476298426738103 : Int) * 23474539144313974428882121523200) * (23474539144313974428882121523200 : Int) = (-295389435970272810446141105361 : Int) * 23474539144313974428882121523200 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi))) = N3.frac (-295389435970272810446141105361) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-3528634726452016229598918876951 : Int) * 11737269572156987214441060761600 - (-1616622651373397646542105566617 : Int) * 23474539144313974428882121523200) * (23474539144313974428882121523200 : Int) = (-295389423705220936514707743717 : Int) * 23474539144313974428882121523200 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo))) = N3.frac (-295389423705220936514707743717) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-295389435970272810446141105361 : Int) * (733579348259811700902566297600000000000000 : Int) = (-9230919873972562181118485272382536298213 : Int) * 93750000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)))) = N3.frac (-9230919873972562181118485272382536298213) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-295389423705220936514707743717 : Int) * (733579348259811700902566297600000000000000 : Int) = (-9230919490689691124849543345651347418761 : Int) * 93750000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)))) = N3.frac (-9230919490689691124849543345651347418761) (733579348259811700902566297600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-63181119802238005065816420262984808594333 : Int) * 733579348259811700902566297600000000000000 + (-9230919873972562181118485272382536298213 : Int) * 733579348259811700902566297600000000000000) * (366789674129905850451283148800000000000000 : Int) = (-36206019838105283623467452767683672446273 : Int) * 733579348259811700902566297600000000000000 * 733579348259811700902566297600000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi))))) = N3.frac (-36206019838105283623467452767683672446273) (366789674129905850451283148800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (733579348259811700902566297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-63181119445498274114115317562953651591061 : Int) * 733579348259811700902566297600000000000000 + (-9230919490689691124849543345651347418761 : Int) * 733579348259811700902566297600000000000000) * (366789674129905850451283148800000000000000 : Int) = (-36206019468093982619482430454302499504911 : Int) * 733579348259811700902566297600000000000000 * 733579348259811700902566297600000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo))))) = N3.frac (-36206019468093982619482430454302499504911) (366789674129905850451283148800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1467158696519623401805132595200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-1616622651373397646542105566617 : Int) * 1467158696519623401805132595200 - (-205014188915308720450959464517 : Int) * 11737269572156987214441060761600) * (11737269572156987214441060761600 : Int) = (23490859949072117065570149519 : Int) * 11737269572156987214441060761600 * 1467158696519623401805132595200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))) = N3.frac (23490859949072117065570149519) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-808311325573688476298426738103 : Int) * 11737269572156987214441060761600 - (-1640113511387151251425347806547 : Int) * 5868634786078493607220530380800) * (11737269572156987214441060761600 : Int) = (23490860239774298828494330341 : Int) * 5868634786078493607220530380800 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))) = N3.frac (23490860239774298828494330341) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (23490859949072117065570149519 : Int) * (366789674129905850451283148800000000000000 : Int) = (734089373400673371649376466780226616827 : Int) * 93750000000 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi)))) = N3.frac (734089373400673371649376466780226616827) (366789674129905850451283148800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (23490860239774298828494330341 : Int) * (366789674129905850451283148800000000000000 : Int) = (734089382485116551643856390213418556553 : Int) * 93750000000 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo)))) = N3.frac (734089382485116551643856390213418556553) (366789674129905850451283148800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (183394837064952925225641574400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-36206019838105283623467452767683672446273 : Int) * 366789674129905850451283148800000000000000 + (734089373400673371649376466780226616827 : Int) * 366789674129905850451283148800000000000000) * (183394837064952925225641574400000000000000 : Int) = (-17735965232352305125909038150451722914723 : Int) * 366789674129905850451283148800000000000000 * 366789674129905850451283148800000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))))) = N3.frac (-17735965232352305125909038150451722914723) (183394837064952925225641574400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (366789674129905850451283148800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (183394837064952925225641574400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-36206019468093982619482430454302499504911 : Int) * 366789674129905850451283148800000000000000 + (734089382485116551643856390213418556553 : Int) * 366789674129905850451283148800000000000000) * (183394837064952925225641574400000000000000 : Int) = (-17735965042804433033919287032044540474179 : Int) * 366789674129905850451283148800000000000000 * 366789674129905850451283148800000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))))) = N3.frac (-17735965042804433033919287032044540474179) (183394837064952925225641574400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-5520436007296861063837118028087 : Int) * 5868634786078493607220530380800 - (-4531277953816690710679364752209 : Int) * 4694907828862794885776424304640) * (23474539144313974428882121523200 : Int) = (-9477068221217542476468131131599 : Int) * 4694907828862794885776424304640 * 5868634786078493607220530380800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi))) = N3.frac (-9477068221217542476468131131599) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-27602180036449056880458000959613 : Int) * 11737269572156987214441060761600 - (-9062555907651005640722524094829 : Int) * 23474539144313974428882121523200) * (4694907828862794885776424304640 : Int) = (-1895413644229409119802590553991 : Int) * 23474539144313974428882121523200 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo))) = N3.frac (-1895413644229409119802590553991) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (1467158696519623401805132595200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-9477068221217542476468131131599 : Int) * (1467158696519623401805132595200000000000000 : Int) = (-460930293791847446212670449901709546651603 : Int) * 187500000000 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)))) = N3.frac (-460930293791847446212670449901709546651603) (1467158696519623401805132595200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (293431739303924680361026519040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-1895413644229409119802590553991 : Int) * (293431739303924680361026519040000000000000 : Int) = (-92186058757683746654671857089599835315627 : Int) * 187500000000 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)))) = N3.frac (-92186058757683746654671857089599835315627) (293431739303924680361026519040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (1467158696519623401805132595200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (1467158696519623401805132595200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 1467158696519623401805132595200000000000000 + (-460930293791847446212670449901709546651603 : Int) * 1) * (1467158696519623401805132595200000000000000 : Int) = (-460930293791847446212670449901709546651603 : Int) * 1 * 1467158696519623401805132595200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi))))) = N3.frac (-460930293791847446212670449901709546651603) (1467158696519623401805132595200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (293431739303924680361026519040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (293431739303924680361026519040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 293431739303924680361026519040000000000000 + (-92186058757683746654671857089599835315627 : Int) * 1) * (293431739303924680361026519040000000000000 : Int) = (-92186058757683746654671857089599835315627 : Int) * 1 * 293431739303924680361026519040000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo))))) = N3.frac (-92186058757683746654671857089599835315627) (293431739303924680361026519040000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-35143561769566459738428045243831 : Int) * 23474539144313974428882121523200 - (-27602180036449056880458000959613 : Int) * 23474539144313974428882121523200) * (11737269572156987214441060761600 : Int) = (-3770690866558701428985022142109 : Int) * 23474539144313974428882121523200 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi))) = N3.frac (-3770690866558701428985022142109) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-35143561769531211299700456063009 : Int) * 4694907828862794885776424304640 - (-5520436007296861063837118028087 : Int) * 23474539144313974428882121523200) * (11737269572156987214441060761600 : Int) = (-3770690866523452990257432961287 : Int) * 23474539144313974428882121523200 * 4694907828862794885776424304640 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo))) = N3.frac (-3770690866523452990257432961287) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (1173726957215698721444106076160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-3770690866558701428985022142109 : Int) * (1173726957215698721444106076160000000000000 : Int) = (-81959570238481981314856933024998878689443 : Int) * 300000000000 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)))) = N3.frac (-81959570238481981314856933024998878689443) (1173726957215698721444106076160000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (1173726957215698721444106076160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-3770690866523452990257432961287 : Int) * (1173726957215698721444106076160000000000000 : Int) = (-81959570237715822806528390546862465112249 : Int) * 300000000000 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)))) = N3.frac (-81959570237715822806528390546862465112249) (1173726957215698721444106076160000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (1467158696519623401805132595200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (1173726957215698721444106076160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (5868634786078493607220530380800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-460930293791847446212670449901709546651603 : Int) * 1173726957215698721444106076160000000000000 + (-81959570238481981314856933024998878689443 : Int) * 1467158696519623401805132595200000000000000) * (5868634786078493607220530380800000000000000 : Int) = (-2253519026359799691424966464731832580053627 : Int) * 1467158696519623401805132595200000000000000 * 1173726957215698721444106076160000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi))))) = N3.frac (-2253519026359799691424966464731832580053627) (5868634786078493607220530380800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (293431739303924680361026519040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (1173726957215698721444106076160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (1173726957215698721444106076160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-92186058757683746654671857089599835315627 : Int) * 1173726957215698721444106076160000000000000 + (-81959570237715822806528390546862465112249 : Int) * 293431739303924680361026519040000000000000) * (1173726957215698721444106076160000000000000 : Int) = (-450703805268450809425215818905261806374757 : Int) * 293431739303924680361026519040000000000000 * 1173726957215698721444106076160000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo))))) = N3.frac (-450703805268450809425215818905261806374757) (1173726957215698721444106076160000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-41275979667382537390174720129911 : Int) * 23474539144313974428882121523200 - (-35143561769531211299700456063009 : Int) * 23474539144313974428882121523200) * (11737269572156987214441060761600 : Int) = (-3066208948925663045237132033451 : Int) * 23474539144313974428882121523200 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi))) = N3.frac (-3066208948925663045237132033451) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-41275979667199394679163515949089 : Int) * 23474539144313974428882121523200 - (-35143561769566459738428045243831 : Int) * 23474539144313974428882121523200) * (11737269572156987214441060761600 : Int) = (-3066208948816467470367735352629 : Int) * 23474539144313974428882121523200 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo))) = N3.frac (-3066208948816467470367735352629) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (5868634786078493607220530380800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-3066208948925663045237132033451 : Int) * (5868634786078493607220530380800000000000000 : Int) = (-6835127338345282613071153156735000980639 : Int) * 500000000000 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)))) = N3.frac (-6835127338345282613071153156735000980639) (5868634786078493607220530380800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (5868634786078493607220530380800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-3066208948816467470367735352629 : Int) * (5868634786078493607220530380800000000000000 : Int) = (-6835127338101866175558747604498931660481 : Int) * 500000000000 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)))) = N3.frac (-6835127338101866175558747604498931660481) (5868634786078493607220530380800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (5868634786078493607220530380800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (5868634786078493607220530380800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-2253519026359799691424966464731832580053627 : Int) * 5868634786078493607220530380800000000000000 + (-6835127338345282613071153156735000980639 : Int) * 5868634786078493607220530380800000000000000) * (2934317393039246803610265190400000000000000 : Int) = (-1130177076849072487019018808944283790517133 : Int) * 5868634786078493607220530380800000000000000 * 5868634786078493607220530380800000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi))))) = N3.frac (-1130177076849072487019018808944283790517133) (2934317393039246803610265190400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (1173726957215698721444106076160000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (5868634786078493607220530380800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-450703805268450809425215818905261806374757 : Int) * 5868634786078493607220530380800000000000000 + (-6835127338101866175558747604498931660481 : Int) * 1173726957215698721444106076160000000000000) * (2934317393039246803610265190400000000000000 : Int) = (-1130177076840177956650818921065403981767133 : Int) * 1173726957215698721444106076160000000000000 * 5868634786078493607220530380800000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo))))) = N3.frac (-1130177076840177956650818921065403981767133) (2934317393039246803610265190400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-9281471057715956824284606271683 : Int) * 23474539144313974428882121523200 - (-41275979667199394679163515949089 : Int) * 4694907828862794885776424304640) * (11737269572156987214441060761600 : Int) = (-2565687810690194721129757704663 : Int) * 4694907828862794885776424304640 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi))) = N3.frac (-2565687810690194721129757704663) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-46407355288544535682695442177593 : Int) * 23474539144313974428882121523200 - (-41275979667382537390174720129911 : Int) * 23474539144313974428882121523200) * (11737269572156987214441060761600 : Int) = (-2565687810580999146260361023841 : Int) * 23474539144313974428882121523200 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo))) = N3.frac (-2565687810580999146260361023841) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-2565687810690194721129757704663 : Int) * (1 : Int) = (0 : Int) * 1 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-2565687810580999146260361023841 : Int) * (1 : Int) = (0 : Int) * 1 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-1130177076849072487019018808944283790517133 : Int) * 1 + (0 : Int) * 2934317393039246803610265190400000000000000) * (2934317393039246803610265190400000000000000 : Int) = (-1130177076849072487019018808944283790517133 : Int) * 2934317393039246803610265190400000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi))))) = N3.frac (-1130177076849072487019018808944283790517133) (2934317393039246803610265190400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-1130177076840177956650818921065403981767133 : Int) * 1 + (0 : Int) * 2934317393039246803610265190400000000000000) * (2934317393039246803610265190400000000000000 : Int) = (-1130177076840177956650818921065403981767133 : Int) * 2934317393039246803610265190400000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo))))) = N3.frac (-1130177076840177956650818921065403981767133) (2934317393039246803610265190400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (733579348259811700902566297600 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1467158696519623401805132595200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (58686347860784936072205303808 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-307962509281555605188038249221 : Int) * 1467158696519623401805132595200 - (-205014188915308720450959464517 : Int) * 733579348259811700902566297600) * (58686347860784936072205303808 : Int) = (-16436433185912099597004681357 : Int) * 733579348259811700902566297600 * 1467158696519623401805132595200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))) = N3.frac (-16436433185912099597004681357) (58686347860784936072205303808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (469490782886279488577642430464 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-197096005939221719868913395885 : Int) * 11737269572156987214441060761600 - (-1640113511387151251425347806547 : Int) * 469490782886279488577642430464) * (5868634786078493607220530380800 : Int) = (-1643643318546695872648743545289 : Int) * 469490782886279488577642430464 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))) = N3.frac (-1643643318546695872648743545289) (5868634786078493607220530380800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (2347453914431397442888212152320 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-1264545590725371274935847348731 : Int) * 23474539144313974428882121523200 - (-10252804778817084106741161061167 : Int) * 2347453914431397442888212152320) * (23474539144313974428882121523200 : Int) = (-2392651128436628642617312426143 : Int) * 2347453914431397442888212152320 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi))) = N3.frac (-2392651128436628642617312426143) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (2934317393039246803610265190400 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-1580681988380460021332417413311 : Int) * 23474539144313974428882121523200 - (-10252804778852332545468750241989 : Int) * 2934317393039246803610265190400) * (23474539144313974428882121523200 : Int) = (-2392651128191347625190589064499 : Int) * 2934317393039246803610265190400 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo))) = N3.frac (-2392651128191347625190589064499) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (58686347860784936072205303808 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-16436433185912099597004681357 : Int) * 23474539144313974428882121523200 + (-2392651128436628642617312426143 : Int) * 58686347860784936072205303808) * (23474539144313974428882121523200 : Int) = (-8967224402801468481419184968943 : Int) * 58686347860784936072205303808 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi)))) = N3.frac (-8967224402801468481419184968943) (23474539144313974428882121523200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-1643643318546695872648743545289 : Int) * 23474539144313974428882121523200 + (-2392651128191347625190589064499 : Int) * 5868634786078493607220530380800) * (4694907828862794885776424304640 : Int) = (-1793444880475626223157112649131 : Int) * 5868634786078493607220530380800 * 23474539144313974428882121523200 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo)))) = N3.frac (-1793444880475626223157112649131) (4694907828862794885776424304640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (139919156696283664875520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-134449338439650000 : Int) * (157148464642155793327314923 : Int) * (139919156696283664875520000000000000000 : Int) = (-422570142158891515712922065024499597939 : Int) * 106749844891573841 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G004082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-422570142158891515712922065024499597939) (139919156696283664875520000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (106749844891573841 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (1119353253570269319004160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-134449338439650000 : Int) * (1257187716482548928405104471 : Int) * (1119353253570269319004160000000000000000 : Int) = (-3380561135510659430564566566401887573503 : Int) * 106749844891573841 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G004082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-3380561135510659430564566566401887573503) (1119353253570269319004160000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (2934317393039246803610265190400 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (2347453914431397442888212152320 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-9062555907651005640722524094829 : Int) * 2934317393039246803610265190400 - (-1580681988380460021332417413311 : Int) * 11737269572156987214441060761600) * (2347453914431397442888212152320 : Int) = (-547965590825833111078570888317 : Int) * 11737269572156987214441060761600 * 2934317393039246803610265190400 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi))) = N3.frac (-547965590825833111078570888317) (2347453914431397442888212152320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (5868634786078493607220530380800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (2347453914431397442888212152320 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-4531277953816690710679364752209 : Int) * 2347453914431397442888212152320 - (-1264545590725371274935847348731 : Int) * 5868634786078493607220530380800) * (11737269572156987214441060761600 : Int) = (-2739827954006525046679492760763 : Int) * 5868634786078493607220530380800 * 2347453914431397442888212152320 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo))) = N3.frac (-2739827954006525046679492760763) (11737269572156987214441060761600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (139919156696283664875520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (2347453914431397442888212152320 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (71638608228497236416266240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-422570142158891515712922065024499597939 : Int) * 2347453914431397442888212152320 + (-547965590825833111078570888317 : Int) * 139919156696283664875520000000000000000) * (71638608228497236416266240000000000000000 : Int) = (-233078495513191601280568187390108491410393 : Int) * 139919156696283664875520000000000000000 * 2347453914431397442888212152320 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)))) = N3.frac (-233078495513191601280568187390108491410393) (71638608228497236416266240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (1119353253570269319004160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (11737269572156987214441060761600 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (71638608228497236416266240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-3380561135510659430564566566401887573503 : Int) * 11737269572156987214441060761600 + (-2739827954006525046679492760763 : Int) * 1119353253570269319004160000000000000000) * (71638608228497236416266240000000000000000 : Int) = (-233078495399772810530494398682112162126067 : Int) * 1119353253570269319004160000000000000000 * 11737269572156987214441060761600 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)))) = N3.frac (-233078495399772810530494398682112162126067) (71638608228497236416266240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (71638608228497236416266240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (71638608228497236416266240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-233078495513191601280568187390108491410393 : Int) * 1 + (0 : Int) * 71638608228497236416266240000000000000000) * (71638608228497236416266240000000000000000 : Int) = (-233078495513191601280568187390108491410393 : Int) * 71638608228497236416266240000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)))) + (0 : Rat)) = N3.frac (-233078495513191601280568187390108491410393) (71638608228497236416266240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (71638608228497236416266240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (71638608228497236416266240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-233078495399772810530494398682112162126067 : Int) * 1 + (0 : Int) * 71638608228497236416266240000000000000000) * (71638608228497236416266240000000000000000 : Int) = (-233078495399772810530494398682112162126067 : Int) * 71638608228497236416266240000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)))) + (0 : Rat)) = N3.frac (-233078495399772810530494398682112162126067) (71638608228497236416266240000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (23474539144313974428882121523200 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (71638608228497236416266240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (143277216456994472832532480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-8967224402801468481419184968943 : Int) * 71638608228497236416266240000000000000000 - (-233078495399772810530494398682112162126067 : Int) * 23474539144313974428882121523200) * (143277216456994472832532480000000000000000 : Int) = (411425396544165564411701779731515584017759 : Int) * 23474539144313974428882121523200 * 71638608228497236416266240000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)))) + (0 : Rat))) = N3.frac (411425396544165564411701779731515584017759) (143277216456994472832532480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (4694907828862794885776424304640 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (71638608228497236416266240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (143277216456994472832532480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-1793444880475626223157112649131 : Int) * 71638608228497236416266240000000000000000 - (-233078495513191601280568187390108491410393 : Int) * 4694907828862794885776424304640) * (143277216456994472832532480000000000000000 : Int) = (411425396773586992137640505360935976961411 : Int) * 4694907828862794885776424304640 * 71638608228497236416266240000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)))) + (0 : Rat))) = N3.frac (411425396773586992137640505360935976961411) (143277216456994472832532480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (183394837064952925225641574400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (91697418532476462612820787200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-17735965232352305125909038150451722914723 : Int) * (91697418532476462612820787200000000000000 : Int) = (-17735965232352305125909038150451722914723 : Int) * 1 * 183394837064952925225641574400000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi)))))) = N3.frac (-17735965232352305125909038150451722914723) (91697418532476462612820787200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (183394837064952925225641574400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (91697418532476462612820787200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-17735965042804433033919287032044540474179 : Int) * (91697418532476462612820787200000000000000 : Int) = (-17735965042804433033919287032044540474179 : Int) * 1 * 183394837064952925225641574400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo)))))) = N3.frac (-17735965042804433033919287032044540474179) (91697418532476462612820787200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (143277216456994472832532480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (91697418532476462612820787200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (2292435463311911565320519680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((411425396544165564411701779731515584017759 : Int) * 91697418532476462612820787200000000000000 - (-17735965042804433033919287032044540474179 : Int) * 143277216456994472832532480000000000000000) * (2292435463311911565320519680000000000000000 : Int) = (7026205470776759856435210651505362856138619 : Int) * 143277216456994472832532480000000000000000 * 91697418532476462612820787200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))))))) = N3.frac (7026205470776759856435210651505362856138619) (2292435463311911565320519680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (143277216456994472832532480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (91697418532476462612820787200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (2292435463311911565320519680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((411425396773586992137640505360935976961411 : Int) * 91697418532476462612820787200000000000000 - (-17735965232352305125909038150451722914723 : Int) * 143277216456994472832532480000000000000000) * (2292435463311911565320519680000000000000000 : Int) = (7026205479186199502349974039536268704250651 : Int) * 143277216456994472832532480000000000000000 * 91697418532476462612820787200000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))))))) = N3.frac (7026205479186199502349974039536268704250651) (2292435463311911565320519680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (2292435463311911565320519680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((7026205470776759856435210651505362856138619 : Int) * 2934317393039246803610265190400000000000000 - (-1130177076840177956650818921065403981767133 : Int) * 2292435463311911565320519680000000000000000) * (73357934825981170090256629760000000000000000 : Int) = (253093001985860764322197213874806710940614133 : Int) * 2292435463311911565320519680000000000000000 * 2934317393039246803610265190400000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)))))) = N3.frac (253093001985860764322197213874806710940614133) (73357934825981170090256629760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (2292435463311911565320519680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (2934317393039246803610265190400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((7026205479186199502349974039536268704250651 : Int) * 2934317393039246803610265190400000000000000 - (-1130177076849072487019018808944283790517133 : Int) * 2292435463311911565320519680000000000000000) * (73357934825981170090256629760000000000000000 : Int) = (253093002255185196250674639488767693298949157 : Int) * 2292435463311911565320519680000000000000000 * 2934317393039246803610265190400000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)))))) = N3.frac (253093002255185196250674639488767693298949157) (73357934825981170090256629760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (44402823877 : Int) * (68719476736 : Int) = (44402823877 : Int) * 1 * 137438953472 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G004082FS48.d.lo) = N3.frac (44402823877) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (355222591873 : Int) * (549755813888 : Int) = (355222591873 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G004082FS48.d.hi) = N3.frac (355222591873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((253093001985860764322197213874806710940614133 : Int) * 549755813888 - (355222591873 : Int) * 73357934825981170090256629760000000000000000) * (73357934825981170090256629760000000000000000 : Int) = (205693056255328778749464721133556710940614133 : Int) * 73357934825981170090256629760000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G004082FS48.d.hi)) = N3.frac (205693056255328778749464721133556710940614133) (73357934825981170090256629760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((253093002255185196250674639488767693298949157 : Int) * 68719476736 - (44402823877 : Int) * 73357934825981170090256629760000000000000000) * (73357934825981170090256629760000000000000000 : Int) = (205693056639008982018040623918767693298949157 : Int) * 73357934825981170090256629760000000000000000 * 68719476736 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G004082FS48.d.lo)) = N3.frac (205693056639008982018040623918767693298949157) (73357934825981170090256629760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G004082D.lo = N3.frac (205693056255328778749464721133556710940614133) (73357934825981170090256629760000000000000000) := by simp only [q11EdgeS005G004082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G004082D.hi = N3.frac (205693056639008982018040623918767693298949157) (73357934825981170090256629760000000000000000) := by simp only [q11EdgeS005G004082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (205693056255328778749464721133556710940614133 : Int) * 73357934825981170090256629760000000000000000 = (205693056255328778749464721133556710940614133 : Int) * 73357934825981170090256629760000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.hi)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G004082FS48.d.hi)) = q11EdgeS005G004082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (73357934825981170090256629760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (205693056639008982018040623918767693298949157 : Int) * 73357934825981170090256629760000000000000000 = (205693056639008982018040623918767693298949157 : Int) * 73357934825981170090256629760000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E2.l.hi) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E2.a.lo)))) - (((q11EdgeS005G004082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * q11EdgeS005G004082E0.l.lo) + (q11EdgeS005G004082Yp * q11EdgeS005G004082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 0 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 5 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 6 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 7 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082PE.getD 8 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 0 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 1 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 2 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 4 dflt).l.hi) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G004082Xp * (q11EdgeS005G004082FE.getD 3 dflt).l.lo) + (q11EdgeS005G004082Yp * (q11EdgeS005G004082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G004082FS48.d.lo)) = q11EdgeS005G004082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_pos hBridge52, if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G004082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G004082C q11LiteralS005G004082S = q11EdgeS005G004082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G004082C q11LiteralS005G004082S q11EdgeS005G004082X q11EdgeS005G004082Y q11EdgeS005G004082PE q11EdgeS005G004082FE q11EdgeS005G004082E0 q11EdgeS005G004082E2 q11LiteralS005G004082FS48 q11EdgeS005G004082W
    q11EdgeS005G004082X_exact q11EdgeS005G004082Y_exact q11EdgeS005G004082PE_exact q11EdgeS005G004082FE_exact q11EdgeS005G004082E0_exact q11EdgeS005G004082E2_exact q11LiteralS005G004082FS48_exact q11EdgeS005G004082WCore_exact
theorem q11EdgeS005G004082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G004082C q11LiteralS005G004082S = (q11EdgeS005G004082W, q11EdgeS005G004082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G004082C q11LiteralS005G004082S q11EdgeS005G004082X q11EdgeS005G004082Y q11EdgeS005G004082Xp q11EdgeS005G004082Yp q11EdgeS005G004082PE q11EdgeS005G004082FE q11EdgeS005G004082E0 q11EdgeS005G004082E2 q11LiteralS005G004082FS48 q11EdgeS005G004082W q11EdgeS005G004082D
    q11EdgeS005G004082X_exact q11EdgeS005G004082Y_exact q11EdgeS005G004082Xp_exact q11EdgeS005G004082Yp_exact q11EdgeS005G004082PE_exact q11EdgeS005G004082FE_exact q11EdgeS005G004082E0_exact q11EdgeS005G004082E2_exact q11LiteralS005G004082FS48_exact q11EdgeS005G004082WCore_exact q11EdgeS005G004082DCore_exact
def q11EdgeS005G004082TAtanMagnitude : Rat := ((210356471 : Rat) / 250000000)
def q11EdgeS005G004082TAtanReduced : Rat := ((210356471 : Rat) / 250000000)
def q11EdgeS005G004082TAtanRatio : Rat := ((91425884 : Rat) / 1631069413)
def q11EdgeS005G004082TAtanDown : Rat := ((30815311027 : Rat) / 549755813888)
def q11EdgeS005G004082TAtanUp : Rat := ((61630622055 : Rat) / 1099511627776)
def q11EdgeS005G004082TAtanIndex : Nat := 3
theorem q11EdgeS005G004082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G004082T = q11EdgeS005G004082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G004082T = N3.frac (210356471) (250000000) := by simp only [q11LiteralS005G004082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (250000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 250000000 ≤ (210356471 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G004082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G004082TAtanMagnitude = N3.frac (210356471) (250000000) := by simp only [q11EdgeS005G004082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (210356471 : Int) * 250000000 = (210356471 : Int) * 250000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G004082T = q11EdgeS005G004082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G004082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G004082TAtanMagnitude = q11EdgeS005G004082TAtanReduced := by
  have hBridge1 : q11EdgeS005G004082TAtanMagnitude = N3.frac (210356471) (250000000) := by simp only [q11EdgeS005G004082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G004082TAtanReduced = N3.frac (210356471) (250000000) := by simp only [q11EdgeS005G004082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (250000000 : Int) := by decide +kernel
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : (210356471 : Int) * 1 ≤ (1 : Int) * 250000000 := by decide +kernel
  have hBridge7 : q11EdgeS005G004082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt4 hInt5 hInt6
  have hBridge8 : (q11AtanPArg082 q11EdgeS005G004082TAtanMagnitude) = q11EdgeS005G004082TAtanMagnitude := by rw [q11AtanPArg082, if_neg (not_lt_of_ge hBridge7)]
  have hBridge9 : (q11AtanPArg082 q11EdgeS005G004082TAtanMagnitude) = N3.frac (210356471) (250000000) := hBridge8.trans hBridge1
  have hInt10 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210356471 : Int) * 250000000 = (210356471 : Int) * 250000000 := by decide +kernel
  have hBridge13 : (q11AtanPArg082 q11EdgeS005G004082TAtanMagnitude) = q11EdgeS005G004082TAtanReduced := by simpa only [hBridge9, hBridge2] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G004082TAtanIndex_exact : atIdx q11EdgeS005G004082TAtanReduced = q11EdgeS005G004082TAtanIndex := by
  have hBridge1 : q11EdgeS005G004082TAtanReduced = N3.frac (210356471) (250000000) := by simp only [q11EdgeS005G004082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt28 : (1 : Int) * 250000000 ≤ (210356471 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (250000000 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 250000000 ≤ (210356471 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (250000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 250000000 ≤ (210356471 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G004082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G004082TAtanIndex]
theorem q11EdgeS005G004082TAtanRatio_exact : (q11EdgeS005G004082TAtanReduced - (q11EdgeS005G004082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G004082TAtanReduced * ((q11EdgeS005G004082TAtanIndex : Rat) / 4)) = q11EdgeS005G004082TAtanRatio := by
  have hBridge1 : q11EdgeS005G004082TAtanReduced = N3.frac (210356471) (250000000) := by simp only [q11EdgeS005G004082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G004082TAtanRatio = N3.frac (91425884) (1631069413) := by simp only [q11EdgeS005G004082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G004082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G004082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G004082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G004082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((210356471 : Int) * 4 - (3 : Int) * 250000000) * (250000000 : Int) = (22856471 : Int) * 250000000 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G004082TAtanReduced - ((q11EdgeS005G004082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (22856471) (250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (210356471 : Int) * (3 : Int) * (1000000000 : Int) = (631069413 : Int) * 250000000 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G004082TAtanReduced * ((q11EdgeS005G004082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (631069413) (1000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1000000000 + (631069413 : Int) * 1) * (1000000000 : Int) = (1631069413 : Int) * 1 * 1000000000 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G004082TAtanReduced * ((q11EdgeS005G004082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1631069413) (1000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1631069413 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1631069413 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (22856471 : Int) * 1000000000 * (1631069413 : Int) = (91425884 : Int) * 250000000 * (1631069413 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G004082TAtanReduced - ((q11EdgeS005G004082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082TAtanReduced * ((q11EdgeS005G004082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (91425884) (1631069413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (1631069413 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (1631069413 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (91425884 : Int) * 1631069413 = (91425884 : Int) * 1631069413 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G004082TAtanReduced - ((q11EdgeS005G004082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G004082TAtanReduced * ((q11EdgeS005G004082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G004082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G004082TAtanDown_exact : rdn q11EdgeS005G004082TAtanRatio = q11EdgeS005G004082TAtanDown := by
  have hBridge1 : q11EdgeS005G004082TAtanRatio = N3.frac (91425884) (1631069413) := by simp only [q11EdgeS005G004082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (1631069413 : Nat) := by decide +kernel
  have hInt3 : (61630622054 : Int) * 1631069413 ≤ (91425884 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (91425884 : Int) * 1099511627776 < ((61630622054 : Int)+1) * 1631069413 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G004082TAtanRatio * (1099511627776 : Rat)⌋ = (61630622054 : Int) := N3.floor_mul (61630622054 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G004082TAtanRatio) = N3.frac (61630622054) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (61630622054 : Int) * 549755813888 = (30815311027 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G004082TAtanRatio) = q11EdgeS005G004082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G004082TAtanUp_exact : rup q11EdgeS005G004082TAtanRatio = q11EdgeS005G004082TAtanUp := by
  have hBridge1 : q11EdgeS005G004082TAtanRatio = N3.frac (91425884) (1631069413) := by simp only [q11EdgeS005G004082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G004082TAtanRatio) = N3.frac (-91425884) (1631069413) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (91425884) (1631069413))
  have hInt3 : 0 < (1631069413 : Nat) := by decide +kernel
  have hInt4 : (-61630622055 : Int) * 1631069413 ≤ (-91425884 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-91425884 : Int) * 1099511627776 < ((-61630622055 : Int)+1) * 1631069413 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G004082TAtanRatio) * (1099511627776 : Rat)⌋ = (-61630622055 : Int) := N3.floor_mul (-61630622055 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G004082TAtanRatio) = N3.frac (61630622055) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G004082TAtanUp = N3.frac (61630622055) (1099511627776) := by simp only [q11EdgeS005G004082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (61630622055 : Int) * 1099511627776 = (61630622055 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G004082TAtanRatio) = q11EdgeS005G004082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G004082TAtanH0 : Rat := ((8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS005G004082TAtanH1 : Rat := ((9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS005G004082TAtanH2 : Rat := ((19088809915979072034344435462369119732006268010931994589116785817174902237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS005G004082TAtanH3 : Rat := ((9020999652889802874276732180699358590137625650095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS005G004082TAtanH4 : Rat := ((3315999753397013500289423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS005G004082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G004082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G004082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G004082TAtanP1 : Rat := ((949583393690747794729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G004082TAtanP2 : Rat := ((901708621573237718729195186916976720183441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G004082TAtanP3 : Rat := ((856247532993721312786289162528566318965706109073856175092882489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G004082TAtanP4 : Rat := ((813078438219508427049578411043340534072894903986767137359790733588432653020690600481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G004082TAtanP5 : Rat := ((772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G004082TAtanP6 : Rat := ((733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G004082TAtanH6_exact : hsum (-q11EdgeS005G004082TAtanDown ^ 2) 6 0 = q11EdgeS005G004082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G004082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G004082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G004082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G004082TAtanH5_exact : hsum (-q11EdgeS005G004082TAtanDown ^ 2) 5 1 = q11EdgeS005G004082TAtanH5 := by
  have hBridge1 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (-949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G004082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-949583393690747794729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH6)) = q11EdgeS005G004082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G004082TAtanDown ^ 2) 5 0 q11EdgeS005G004082TAtanH6 q11EdgeS005G004082TAtanH5
    q11EdgeS005G004082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_0f500439409993c5 : q11EdgeS005G004082TAtanH4 = N3.frac (3315999753397013500289423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanH4_exact : hsum (-q11EdgeS005G004082TAtanDown ^ 2) 4 2 = q11EdgeS005G004082TAtanH4 := by
  have hBridge1 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (-949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G004082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-949583393690747794729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-949583393690747794729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH5) = N3.frac (-949583393690747794729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-949583393690747794729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3315999753397013500289423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH5)) = N3.frac (3315999753397013500289423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082TAtanH4 = N3.frac (3315999753397013500289423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0f500439409993c5
  have hInt23 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (3315999753397013500289423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3315999753397013500289423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH5)) = q11EdgeS005G004082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G004082TAtanDown ^ 2) 4 1 q11EdgeS005G004082TAtanH5 q11EdgeS005G004082TAtanH4
    q11EdgeS005G004082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f768cfab83b677a4 : q11EdgeS005G004082TAtanH3 = N3.frac (9020999652889802874276732180699358590137625650095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanH3_exact : hsum (-q11EdgeS005G004082TAtanDown ^ 2) 3 3 = q11EdgeS005G004082TAtanH3 := by
  have hBridge1 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (-949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082TAtanH4 = N3.frac (3315999753397013500289423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0f500439409993c5
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-949583393690747794729 : Int) * (3315999753397013500289423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3148818299308418872652531676091799140493851367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH4) = N3.frac (-3148818299308418872652531676091799140493851367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3148818299308418872652531676091799140493851367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9020999652889802874276732180699358590137625650095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH4)) = N3.frac (9020999652889802874276732180699358590137625650095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082TAtanH3 = N3.frac (9020999652889802874276732180699358590137625650095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f768cfab83b677a4
  have hInt23 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (9020999652889802874276732180699358590137625650095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9020999652889802874276732180699358590137625650095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH4)) = q11EdgeS005G004082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G004082TAtanDown ^ 2) 3 2 q11EdgeS005G004082TAtanH4 q11EdgeS005G004082TAtanH3
    q11EdgeS005G004082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5ebef671f1b06149 : q11EdgeS005G004082TAtanH2 = N3.frac (19088809915979072034344435462369119732006268010931994589116785817174902237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanH2_exact : hsum (-q11EdgeS005G004082TAtanDown ^ 2) 2 4 = q11EdgeS005G004082TAtanH2 := by
  have hBridge1 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (-949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082TAtanH3 = N3.frac (9020999652889802874276732180699358590137625650095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f768cfab83b677a4
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-949583393690747794729 : Int) * (9020999652889802874276732180699358590137625650095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-8566191464874156884941557572558964437641211984863388358746266239349255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH3) = N3.frac (-8566191464874156884941557572558964437641211984863388358746266239349255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-8566191464874156884941557572558964437641211984863388358746266239349255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19088809915979072034344435462369119732006268010931994589116785817174902237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH3)) = N3.frac (19088809915979072034344435462369119732006268010931994589116785817174902237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082TAtanH2 = N3.frac (19088809915979072034344435462369119732006268010931994589116785817174902237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ebef671f1b06149
  have hInt23 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (19088809915979072034344435462369119732006268010931994589116785817174902237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19088809915979072034344435462369119732006268010931994589116785817174902237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH3)) = q11EdgeS005G004082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G004082TAtanDown ^ 2) 2 3 q11EdgeS005G004082TAtanH3 q11EdgeS005G004082TAtanH2
    q11EdgeS005G004082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5a42f210cf5f9de5 : q11EdgeS005G004082TAtanH1 = N3.frac (9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanH1_exact : hsum (-q11EdgeS005G004082TAtanDown ^ 2) 1 5 = q11EdgeS005G004082TAtanH1 := by
  have hBridge1 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (-949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082TAtanH2 = N3.frac (19088809915979072034344435462369119732006268010931994589116785817174902237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5ebef671f1b06149
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-949583393690747794729 : Int) * (19088809915979072034344435462369119732006268010931994589116785817174902237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-18126416901533005492827813343665247078385695595760453621547770875949001607703938034093918908773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH2) = N3.frac (-18126416901533005492827813343665247078385695595760453621547770875949001607703938034093918908773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-18126416901533005492827813343665247078385695595760453621547770875949001607703938034093918908773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH2)) = N3.frac (9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082TAtanH1 = N3.frac (9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a42f210cf5f9de5
  have hInt23 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH2)) = q11EdgeS005G004082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G004082TAtanDown ^ 2) 1 4 q11EdgeS005G004082TAtanH2 q11EdgeS005G004082TAtanH1
    q11EdgeS005G004082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_83b9b0eb89d2aea2 : q11EdgeS005G004082TAtanH0 = N3.frac (8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanH0_exact : hsum (-q11EdgeS005G004082TAtanDown ^ 2) 0 6 = q11EdgeS005G004082TAtanH0 := by
  have hBridge1 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (-949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G004082TAtanH1 = N3.frac (9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5a42f210cf5f9de5
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-949583393690747794729 : Int) * (9618846342819760530312836525038493707476785098630544035787956358165706401816670418514817059262107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-9133896753604626290961798968737849696505978182964964184781138077764969249539551028585372654846913016485220314244034003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH1) = N3.frac (-9133896753604626290961798968737849696505978182964964184781138077764969249539551028585372654846913016485220314244034003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-9133896753604626290961798968737849696505978182964964184781138077764969249539551028585372654846913016485220314244034003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH1)) = N3.frac (8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G004082TAtanH0 = N3.frac (8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83b9b0eb89d2aea2
  have hInt23 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G004082TAtanDown ^ 2)) * q11EdgeS005G004082TAtanH1)) = q11EdgeS005G004082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G004082TAtanDown ^ 2) 0 5 q11EdgeS005G004082TAtanH1 q11EdgeS005G004082TAtanH0
    q11EdgeS005G004082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G004082TAtanP0_exact : (q11EdgeS005G004082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G004082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G004082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G004082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_4345ed9d5361200d : q11EdgeS005G004082TAtanP1 = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanP1_exact : (q11EdgeS005G004082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G004082TAtanP1 := by
  have hBridge1 : q11EdgeS005G004082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G004082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge9 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (949583393690747794729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G004082TAtanP0 * (q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G004082TAtanP1 = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4345ed9d5361200d
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (949583393690747794729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (949583393690747794729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082TAtanP0 * (q11EdgeS005G004082TAtanDown ^ 2)) = q11EdgeS005G004082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082TAtanDown ^ 2) 0 q11EdgeS005G004082TAtanP0 q11EdgeS005G004082TAtanP1 q11EdgeS005G004082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_84d3e1e68cdb1efa : q11EdgeS005G004082TAtanP2 = N3.frac (901708621573237718729195186916976720183441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanP2_exact : (q11EdgeS005G004082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G004082TAtanP2 := by
  have hBridge1 : q11EdgeS005G004082TAtanP1 = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4345ed9d5361200d
  have hBridge2 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge9 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (949583393690747794729 : Int) * (949583393690747794729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (901708621573237718729195186916976720183441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G004082TAtanP1 * (q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (901708621573237718729195186916976720183441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G004082TAtanP2 = N3.frac (901708621573237718729195186916976720183441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84d3e1e68cdb1efa
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (901708621573237718729195186916976720183441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (901708621573237718729195186916976720183441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082TAtanP1 * (q11EdgeS005G004082TAtanDown ^ 2)) = q11EdgeS005G004082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082TAtanDown ^ 2) 1 q11EdgeS005G004082TAtanP1 q11EdgeS005G004082TAtanP2 q11EdgeS005G004082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_890f94533cea5aec : q11EdgeS005G004082TAtanP3 = N3.frac (856247532993721312786289162528566318965706109073856175092882489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanP3_exact : (q11EdgeS005G004082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G004082TAtanP3 := by
  have hBridge1 : q11EdgeS005G004082TAtanP2 = N3.frac (901708621573237718729195186916976720183441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_84d3e1e68cdb1efa
  have hBridge2 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge9 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (901708621573237718729195186916976720183441 : Int) * (949583393690747794729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (856247532993721312786289162528566318965706109073856175092882489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G004082TAtanP2 * (q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (856247532993721312786289162528566318965706109073856175092882489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G004082TAtanP3 = N3.frac (856247532993721312786289162528566318965706109073856175092882489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_890f94533cea5aec
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (856247532993721312786289162528566318965706109073856175092882489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (856247532993721312786289162528566318965706109073856175092882489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082TAtanP2 * (q11EdgeS005G004082TAtanDown ^ 2)) = q11EdgeS005G004082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082TAtanDown ^ 2) 2 q11EdgeS005G004082TAtanP2 q11EdgeS005G004082TAtanP3 q11EdgeS005G004082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_8ec0bf12d3bba332 : q11EdgeS005G004082TAtanP4 = N3.frac (813078438219508427049578411043340534072894903986767137359790733588432653020690600481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanP4_exact : (q11EdgeS005G004082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G004082TAtanP4 := by
  have hBridge1 : q11EdgeS005G004082TAtanP3 = N3.frac (856247532993721312786289162528566318965706109073856175092882489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_890f94533cea5aec
  have hBridge2 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge9 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (856247532993721312786289162528566318965706109073856175092882489 : Int) * (949583393690747794729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (813078438219508427049578411043340534072894903986767137359790733588432653020690600481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G004082TAtanP3 * (q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (813078438219508427049578411043340534072894903986767137359790733588432653020690600481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G004082TAtanP4 = N3.frac (813078438219508427049578411043340534072894903986767137359790733588432653020690600481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8ec0bf12d3bba332
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (813078438219508427049578411043340534072894903986767137359790733588432653020690600481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (813078438219508427049578411043340534072894903986767137359790733588432653020690600481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082TAtanP3 * (q11EdgeS005G004082TAtanDown ^ 2)) = q11EdgeS005G004082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082TAtanDown ^ 2) 3 q11EdgeS005G004082TAtanP3 q11EdgeS005G004082TAtanP4 q11EdgeS005G004082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_f5acf01c8c4160ad : q11EdgeS005G004082TAtanP5 = N3.frac (772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanP5_exact : (q11EdgeS005G004082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G004082TAtanP5 := by
  have hBridge1 : q11EdgeS005G004082TAtanP4 = N3.frac (813078438219508427049578411043340534072894903986767137359790733588432653020690600481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8ec0bf12d3bba332
  have hBridge2 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge9 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (813078438219508427049578411043340534072894903986767137359790733588432653020690600481 : Int) * (949583393690747794729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G004082TAtanP4 * (q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G004082TAtanP5 = N3.frac (772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f5acf01c8c4160ad
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082TAtanP4 * (q11EdgeS005G004082TAtanDown ^ 2)) = q11EdgeS005G004082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082TAtanDown ^ 2) 4 q11EdgeS005G004082TAtanP4 q11EdgeS005G004082TAtanP5 q11EdgeS005G004082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_f9651b45b394ce9e : q11EdgeS005G004082TAtanP6 = N3.frac (733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanP6_exact : (q11EdgeS005G004082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G004082TAtanP6 := by
  have hBridge1 : q11EdgeS005G004082TAtanP5 = N3.frac (772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f5acf01c8c4160ad
  have hBridge2 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (30815311027 : Int) * (30815311027 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (949583393690747794729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge7 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G004082TAtanDown ^ 2) = (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanDown) := pow_two q11EdgeS005G004082TAtanDown
  have hBridge9 : (q11EdgeS005G004082TAtanDown ^ 2) = N3.frac (949583393690747794729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (772085782701253829091656561989011833776727026212392804856848736900186620870518083385532284723869536664649 : Int) * (949583393690747794729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G004082TAtanP5 * (q11EdgeS005G004082TAtanDown ^ 2)) = N3.frac (733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G004082TAtanP6 = N3.frac (733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f9651b45b394ce9e
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G004082TAtanP5 * (q11EdgeS005G004082TAtanDown ^ 2)) = q11EdgeS005G004082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G004082TAtanDown ^ 2) 5 q11EdgeS005G004082TAtanP5 q11EdgeS005G004082TAtanP6 q11EdgeS005G004082TAtanP5_exact hBridge19
def q11EdgeS005G004082TAtanSeries : QI := ⟨((1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053 : Rat) / (45045 * 2 ^ 507)), ((1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS005G004082TAtanShifted : QI := ⟨((1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G004082TAtanPositive : QI := ⟨((1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS005G004082TAtanValue : QI := ⟨((24034473411 : Rat) / 34359738368), ((384551574577 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4e893d85e117ca64 : q11EdgeS005G004082TAtanSeries.lo = N3.frac (1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_01b7f7416d7c3a77 : q11EdgeS005G004082TAtanSeries.hi = N3.frac (1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G004082TAtanSeries_exact : atser q11EdgeS005G004082TAtanRatio = q11EdgeS005G004082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G004082TAtanRatio q11EdgeS005G004082TAtanDown q11EdgeS005G004082TAtanUp q11EdgeS005G004082TAtanH0 q11EdgeS005G004082TAtanP6 q11EdgeS005G004082TAtanSeries
    q11EdgeS005G004082TAtanDown_exact q11EdgeS005G004082TAtanUp_exact q11EdgeS005G004082TAtanH0_exact q11EdgeS005G004082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G004082TAtanSeries.lo = N3.frac (1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e893d85e117ca64
      have hBridge3 : q11EdgeS005G004082TAtanSeries.hi = N3.frac (1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01b7f7416d7c3a77
      have hBridge4 : q11EdgeS005G004082TAtanDown = N3.frac (30815311027) (549755813888) := by simp only [q11EdgeS005G004082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G004082TAtanUp = N3.frac (61630622055) (1099511627776) := by simp only [q11EdgeS005G004082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G004082TAtanH0 = N3.frac (8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_83b9b0eb89d2aea2
      have hBridge7 : q11EdgeS005G004082TAtanP6 = N3.frac (733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f9651b45b394ce9e
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 549755813888 ≤ (30815311027 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G004082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (30815311027 : Int) * (8728654997358835083824038133639109947717977002435452488899432407247766290797681874158642312028431979488792602816195482157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (268976218590990366634437351627197764410379170209281604936917274553103247301936694882798836785198514715060428516477939895500183845239 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanH0) = N3.frac (268976218590990366634437351627197764410379170209281604936917274553103247301936694882798836785198514715060428516477939895500183845239) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (30815311027 : Int) * (733159837757833868125602325192569521242208264096722407004377810398618619325564211043951446389406262692201117732666306762835121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (22592548433012508952084937152523427466399131058450258183119985578050667605670574135579232187576070142721843810169157280900157777934179267 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanP6) = N3.frac (22592548433012508952084937152523427466399131058450258183119985578050667605670574135579232187576070142721843810169157280900157777934179267) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (22592548433012508952084937152523427466399131058450258183119985578050667605670574135579232187576070142721843810169157280900157777934179267 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (22592548433012508952084937152523427466399131058450258183119985578050667605670574135579232187576070142721843810169157280900157777934179267 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (22592548433012508952084937152523427466399131058450258183119985578050667605670574135579232187576070142721843810169157280900157777934179267) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((268976218590990366634437351627197764410379170209281604936917274553103247301936694882798836785198514715060428516477939895500183845239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (22592548433012508952084937152523427466399131058450258183119985578050667605670574135579232187576070142721843810169157280900157777934179267 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanH0) - ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((268976218590990366634437351627197764410379170209281604936917274553103247301936694882798836785198514715060428516477939895500183845239 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (22592548433012508952084937152523427466399131058450258183119985578050667605670574135579232187576070142721843810169157280900157777934179267 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1056809960430109308604831839213797857257254762007393062837080148673623419719645519401758289124208715338134337677747246419311921242384454618904367288396022363 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanH0) + ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (1056809960430109308604831839213797857257254762007393062837080148673623419719645519401758289124208715338134337677747246419311921242384454618904367288396022363) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((61630622055 : Int) * 549755813888 - (30815311027 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
      have hBridge46 : (q11EdgeS005G004082TAtanUp - q11EdgeS005G004082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((1056809960430109308604831839213797857257254762007393062837080148673623419719645519401758289124208715338134337677747246419311921242384454618904367288396022363 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanH0) + ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G004082TAtanUp - q11EdgeS005G004082TAtanDown)) = N3.frac (1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanH0) - ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G004082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanH0) + ((q11EdgeS005G004082TAtanDown * q11EdgeS005G004082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G004082TAtanUp - q11EdgeS005G004082TAtanDown)) = q11EdgeS005G004082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_fdda3e878fbfa0e1 : q11EdgeS005G004082TAtanShifted.lo = N3.frac (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_3851bdd1c5d16d08 : q11EdgeS005G004082TAtanShifted.hi = N3.frac (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G004082TAtanShifted_exact : atanS q11EdgeS005G004082TAtanReduced = q11EdgeS005G004082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G004082TAtanReduced q11EdgeS005G004082TAtanRatio q11EdgeS005G004082TAtanIndex q11EdgeS005G004082TAtanSeries q11EdgeS005G004082TAtanShifted
    q11EdgeS005G004082TAtanIndex_exact q11EdgeS005G004082TAtanRatio_exact q11EdgeS005G004082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G004082TAtanShifted.lo = N3.frac (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdda3e878fbfa0e1
      have hBridge3 : q11EdgeS005G004082TAtanShifted.hi = N3.frac (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3851bdd1c5d16d08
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
      have hBridge22 : q11EdgeS005G004082TAtanSeries.lo = N3.frac (1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4e893d85e117ca64
      have hBridge23 : q11EdgeS005G004082TAtanSeries.hi = N3.frac (1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01b7f7416d7c3a77
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1056809960430109152038471198437110819308640295020040720691101913613334210698145463510631781827129955774055277775581157356934316770124497980810966204533702053 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Int) * 500000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G004082TAtanSeries.lo) = N3.frac (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1056809960447274733830537878039796886458430686841675973400598657644625705516316035756145049665995725642393980724731426608809450701408557898259047563252204123 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G004082TAtanSeries.hi) = N3.frac (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G004082TAtanSeries.lo) = q11EdgeS005G004082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G004082TAtanSeries.hi) = q11EdgeS005G004082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G004082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_fea96bec445b0e24 : q11EdgeS005G004082TAtanPositive.lo = N3.frac (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d6198b4c79903df : q11EdgeS005G004082TAtanPositive.hi = N3.frac (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G004082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G004082TAtanPositive_exact : atanP q11EdgeS005G004082TAtanMagnitude = q11EdgeS005G004082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G004082TAtanMagnitude q11EdgeS005G004082TAtanReduced q11EdgeS005G004082TAtanShifted q11EdgeS005G004082TAtanPositive q11EdgeS005G004082TAtanReduced_exact q11EdgeS005G004082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G004082TAtanMagnitude = N3.frac (210356471) (250000000) := by simp only [q11EdgeS005G004082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082TAtanShifted.lo = N3.frac (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fdda3e878fbfa0e1
  have hBridge3 : q11EdgeS005G004082TAtanShifted.hi = N3.frac (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3851bdd1c5d16d08
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (250000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (210356471 : Int) * 1 ≤ (1 : Int) * 250000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G004082TAtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G004082TAtanPositive.lo = N3.frac (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fea96bec445b0e24
  have hBridge10 : q11EdgeS005G004082TAtanPositive.hi = N3.frac (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d6198b4c79903df
  have hInt11 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : q11EdgeS005G004082TAtanShifted.lo = q11EdgeS005G004082TAtanPositive.lo := by simpa only [hBridge2, hBridge9] using N3.eq hInt11 hInt12 hInt13
  have hInt15 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt17 : (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge18 : q11EdgeS005G004082TAtanShifted.hi = q11EdgeS005G004082TAtanPositive.hi := by simpa only [hBridge3, hBridge10] using N3.eq hInt15 hInt16 hInt17
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge14, hBridge18⟩
theorem q11EdgeS005G004082TAtanValue_exact : atanI q11LiteralS005G004082T = q11EdgeS005G004082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G004082T q11EdgeS005G004082TAtanMagnitude q11EdgeS005G004082TAtanPositive q11EdgeS005G004082TAtanValue q11EdgeS005G004082TAtanMagnitude_exact q11EdgeS005G004082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G004082T = N3.frac (210356471) (250000000) := by simp only [q11LiteralS005G004082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G004082TAtanPositive.lo = N3.frac (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fea96bec445b0e24
  have hBridge3 : q11EdgeS005G004082TAtanPositive.hi = N3.frac (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2d6198b4c79903df
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (250000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 250000000 ≤ (210356471 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G004082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (769103149152 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 569694001905115375884020606335416246422230519170600342586813335468113098426188984949868224934934723108158820771320508316326380491421268056745953144725889764621507574628352 rfl
  have hInt11 : (1259039172900116717250605616477196028261025182091284740916648372572327069986701700652025688999424890402542314519596903166402838594037239459276248040014931190680615954774677 : Int) * 1099511627776 < ((769103149152 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1230231290241878160917055198029808409481073203534598063690955947684845237255556197236617386745001223655289551866935636686239431533840054332013611372650110235378492425371647 rfl
  have hBridge12 : (rdn q11EdgeS005G004082TAtanPositive.lo) = N3.frac (769103149152) 1099511627776 := root129_rdn_cert (769103149152 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((769103149154 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 569710421056971690033292570248754797560804158796898687052308329224468440757257709759377431755619628392539131983781206045199243267769705224409903094021231232610485170864127 rfl
  have hInt15 : (1259039172901753754700532018019294009341866021519997199603227253843182473510984323397923671810096123220182854291313905501475301661965494604584760331715342628082498077885803 : Int) * 1099511627776 ≤ (769103149154 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1230214871090021846767783234116469858342499563908299719225460953928489894924487472427108179924316318370909240654474938957366568757491617164349661423354768767389514829135872 rfl
  have hBridge16 : (rup q11EdgeS005G004082TAtanPositive.hi) = N3.frac (769103149154) 1099511627776 := root129_rup_cert (769103149154 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G004082TAtanValue.lo = N3.frac (24034473411) (34359738368) := by simp only [q11EdgeS005G004082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G004082TAtanValue.hi = N3.frac (384551574577) (549755813888) := by simp only [q11EdgeS005G004082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (769103149152 : Int) * 34359738368 = (24034473411 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G004082TAtanPositive.lo) = q11EdgeS005G004082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (769103149154 : Int) * 549755813888 = (384551574577 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G004082TAtanPositive.hi) = q11EdgeS005G004082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G004082T : QI := ⟨((24034473411 : Rat) / 17179869184), ((384551574577 : Rat) / 274877906944)⟩
theorem q11EdgeS005G004082T_exact : smul 2 (atanI q11LiteralS005G004082T) = q11EdgeS005G004082T := by
  exact q11TFromAtan082_exact q11LiteralS005G004082T q11EdgeS005G004082TAtanValue q11EdgeS005G004082T q11EdgeS005G004082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G004082TAtanValue.lo = N3.frac (24034473411) (34359738368) := by simp only [q11EdgeS005G004082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G004082TAtanValue.hi = N3.frac (384551574577) (549755813888) := by simp only [q11EdgeS005G004082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G004082T.lo = N3.frac (24034473411) (17179869184) := by simp only [q11EdgeS005G004082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G004082T.hi = N3.frac (384551574577) (274877906944) := by simp only [q11EdgeS005G004082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (24034473411 : Int) * (17179869184 : Int) = (24034473411 : Int) * 1 * 34359738368 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G004082TAtanValue.lo) = N3.frac (24034473411) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (24034473411 : Int) * 17179869184 = (24034473411 : Int) * 17179869184 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G004082TAtanValue.lo) = q11EdgeS005G004082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (384551574577 : Int) * (274877906944 : Int) = (384551574577 : Int) * 1 * 549755813888 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G004082TAtanValue.hi) = N3.frac (384551574577) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (384551574577 : Int) * 274877906944 = (384551574577 : Int) * 274877906944 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G004082TAtanValue.hi) = q11EdgeS005G004082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
