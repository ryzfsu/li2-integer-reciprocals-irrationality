/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.Edges08_08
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

def q11EdgeS005G009082PE : List EV := [q11EdgeS005G009082P00, q11EdgeS005G009082P01, q11EdgeS005G009082P02, q11EdgeS005G009082P03, q11EdgeS005G009082P04, q11EdgeS005G009082P05, q11EdgeS005G009082P06, q11EdgeS005G009082P07, q11EdgeS005G009082P08]
def q11EdgeS005G009082FE : List EV := [q11EdgeS005G009082F00, q11EdgeS005G009082F01, q11EdgeS005G009082F02, q11EdgeS005G009082F03, q11EdgeS005G009082F04]
theorem q11EdgeS005G009082PE_exact : q11PEdges q11EdgeS005G009082X q11EdgeS005G009082Y = q11EdgeS005G009082PE := by
  change [edge (q11EdgeS005G009082X - pinnedEdge 0) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X - pinnedEdge 1) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X - pinnedEdge 2) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X - pinnedEdge 3) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X - pinnedEdge 4) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X - pinnedEdge 5) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X - pinnedEdge 6) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X - pinnedEdge 7) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X - pinnedEdge 8) q11EdgeS005G009082Y] = q11EdgeS005G009082PE
  rw [q11EdgeS005G009082P00_exact, q11EdgeS005G009082P01_exact, q11EdgeS005G009082P02_exact, q11EdgeS005G009082P03_exact, q11EdgeS005G009082P04_exact, q11EdgeS005G009082P05_exact, q11EdgeS005G009082P06_exact, q11EdgeS005G009082P07_exact, q11EdgeS005G009082P08_exact]
  rfl
theorem q11EdgeS005G009082FE_exact : q11FEdges q11EdgeS005G009082X q11EdgeS005G009082Y = q11EdgeS005G009082FE := by
  change [edge (q11EdgeS005G009082X + frequencyEdge 0) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X + frequencyEdge 1) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X + frequencyEdge 2) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X + frequencyEdge 3) q11EdgeS005G009082Y, edge (q11EdgeS005G009082X + frequencyEdge 4) q11EdgeS005G009082Y] = q11EdgeS005G009082FE
  rw [q11EdgeS005G009082F00_exact, q11EdgeS005G009082F01_exact, q11EdgeS005G009082F02_exact, q11EdgeS005G009082F03_exact, q11EdgeS005G009082F04_exact]
  rfl
def q11EdgeS005G009082W : QI := ⟨((-304774972636705560927843682589314943456073949228357 : Rat) / 67910355651333033170042880000000000000000000000000), ((-76193743113773000236681989717882582168930791959577 : Rat) / 16977588912833258292510720000000000000000000000000)⟩
def q11EdgeS005G009082D : QI := ⟨((16206885099647432357124607688947935399393623 : Rat) / 5349246475920386612778762240000000000000000), ((210689506944324429662838676770307852468879771 : Rat) / 69540204186965025966123909120000000000000000)⟩
theorem q11EdgeS005G009082WCore_exact : q11WIcore q11EdgeS005G009082X q11EdgeS005G009082PE q11EdgeS005G009082FE q11EdgeS005G009082E0 q11EdgeS005G009082E2 q11LiteralS005G009082FS48 = q11EdgeS005G009082W := by
  exact q11WICore082_exact q11EdgeS005G009082X q11EdgeS005G009082PE q11EdgeS005G009082FE q11EdgeS005G009082E0 q11EdgeS005G009082E2 q11LiteralS005G009082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G009082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G009082X = (Li2Lean.P0.Q11Data.N3.frac (174402064654156015361) (168657192715339445000)) := by unfold q11EdgeS005G009082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G009082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (174247377631) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (174247377635) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G009082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (132901769815) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (33225442455) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G009082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (49025154977) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (98050309959) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G009082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (34475462121) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (17237731067) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G009082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (44606731177) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (22303365667) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G009082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (23768853361) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2971106671) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G009082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (310944689) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (1243778757) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G009082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13372894297) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-13372894293) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G009082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-16452261097) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-32904521921) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G009082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17989704201) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (575670534437) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G009082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1502642237289) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1502642237295) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G009082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1396269213779) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (2792538427567) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G009082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2183128705957) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (4366257415771) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G009082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6169347317621) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (3084673658815) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G009082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (69566229205) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (34783114603) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G009082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-247006012179) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-123503006087) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G009082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-166343301687) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-20792912701) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G009082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0034 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((174247377631 : Int) * (1099511627776) - (-32904521921) * (1099511627776)) * (34359738368) = (6473496861) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (174247377631) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-32904521921) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (6473496861) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((174247377635 : Int) * (549755813888) - (-16452261097) * (1099511627776)) * (1099511627776) = (207151899829) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (174247377635) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-16452261097) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (207151899829) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6473496861) (34359738368)), (Li2Lean.P0.Q11Data.N3.frac (207151899829) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((69566229205 : Int) * (549755813888) - (-123503006087) * (274877906944)) * (549755813888) = (262635464497) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (69566229205) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-123503006087) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (262635464497) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((34783114603 : Int) * (1099511627776) - (-247006012179) * (137438953472)) * (1099511627776) = (525270929003) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (34783114603) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-247006012179) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (525270929003) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082E0.g q11EdgeS005G009082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (262635464497) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (525270929003) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((6473496861 : Int) * (549755813888) + (262635464497) * (34359738368)) * (549755813888) = (366211414273) * (34359738368) * (549755813888) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (6473496861) (34359738368)) + (Li2Lean.P0.Q11Data.N3.frac (262635464497) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (366211414273) (549755813888)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((207151899829 : Int) * (1099511627776) + (525270929003) * (1099511627776)) * (34359738368) = (22888213401) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (207151899829) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (525270929003) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (22888213401) (34359738368)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082E0.g q11EdgeS005G009082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (366211414273) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (22888213401) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (88424942254339886940160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((174402064654156015361 : Int) * (1257187716482548928405104471)) * (88424942254339886940160000000000000000000000000) = (219256133412400260269857237576231753562285779031) * (168657192715339445000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (174402064654156015361) (168657192715339445000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (219256133412400260269857237576231753562285779031) (88424942254339886940160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (11053117781792485867520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((174402064654156015361 : Int) * (157148464642155793327314923)) * (11053117781792485867520000000000000000000000000) = (27407016690822605216252780657179234070872532203) * (168657192715339445000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (174402064654156015361) (168657192715339445000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (27407016690822605216252780657179234070872532203) (11053117781792485867520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (168657192715339445000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (168657192715339445000) ≤ (174402064654156015361) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (174402064654156015361) (168657192715339445000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (219256133412400260269857237576231753562285779031) (88424942254339886940160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (27407016690822605216252780657179234070872532203) (11053117781792485867520000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0107 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0108 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((17989704201 : Int) * (137438953472) - (34783114603) * (34359738368)) * (137438953472) = (37175702201) * (34359738368) * (137438953472) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (17989704201) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (34783114603) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (37175702201) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((575670534437 : Int) * (274877906944) - (69566229205) * (1099511627776)) * (1099511627776) = (297405617617) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (575670534437) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (69566229205) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (297405617617) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (37175702201) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (297405617617) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (88424942254339886940160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (88424942254339886940160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((219256133412400260269857237576231753562285779031 : Int) * (137438953472) + (37175702201) * (88424942254339886940160000000000000000000000000)) * (88424942254339886940160000000000000000000000000) = (243174092894372480774421974686369693015410779031) * (88424942254339886940160000000000000000000000000) * (137438953472) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (219256133412400260269857237576231753562285779031) (88424942254339886940160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (37175702201) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (243174092894372480774421974686369693015410779031) (88424942254339886940160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (11053117781792485867520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (690819861362030366720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((27407016690822605216252780657179234070872532203 : Int) * (1099511627776) + (297405617617) * (11053117781792485867520000000000000000000000000)) * (690819861362030366720000000000000000000000000) = (1899797601634975471741805278700284513539030333) * (11053117781792485867520000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (27407016690822605216252780657179234070872532203) (11053117781792485867520000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (297405617617) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1899797601634975471741805278700284513539030333) (690819861362030366720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (243174092894372480774421974686369693015410779031) (88424942254339886940160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1899797601634975471741805278700284513539030333) (690819861362030366720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (88424942254339886940160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (88424942254339886940160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((243174092894372480774421974686369693015410779031 : Int) * (2000000000000000000000) + (1693147180559945309417) * (88424942254339886940160000000000000000000000000)) * (88424942254339886940160000000000000000000000000) = (318032313728928257766940693812666037297154139031) * (88424942254339886940160000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (243174092894372480774421974686369693015410779031) (88424942254339886940160000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (318032313728928257766940693812666037297154139031) (88424942254339886940160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (690819861362030366720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (690819861362030366720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((1899797601634975471741805278700284513539030333 : Int) * (1000000000000000000000) + (846573590279972654709) * (690819861362030366720000000000000000000000000)) * (690819861362030366720000000000000000000000000) = (2484627451904942479496203181805155718423510333) * (690819861362030366720000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (1899797601634975471741805278700284513539030333) (690819861362030366720000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2484627451904942479496203181805155718423510333) (690819861362030366720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (318032313728928257766940693812666037297154139031) (88424942254339886940160000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2484627451904942479496203181805155718423510333) (690819861362030366720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((174247377631 : Int) * (274877906944) - (33225442455) * (1099511627776)) * (1099511627776) = (41345607811) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (174247377631) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (33225442455) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (41345607811) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((174247377635 : Int) * (1099511627776) - (132901769815) * (1099511627776)) * (274877906944) = (10336401955) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (174247377635) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (132901769815) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (10336401955) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (41345607811) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (10336401955) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (41345607811)) * (103079215104000000000000) = (289419254677) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (41345607811) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (10336401955)) * (5153960755200000000000) = (14470962737) * (93750000000) * (274877906944) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10336401955) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0220 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((132901769815 : Int) * (1099511627776) - (98050309959) * (1099511627776)) * (68719476736) = (2178216241) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (132901769815) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (98050309959) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2178216241) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((33225442455 : Int) * (549755813888) - (49025154977) * (274877906944)) * (549755813888) = (17425729933) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (33225442455) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (49025154977) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (17425729933) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2178216241) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (17425729933) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (2178216241)) * (1) = (0) * (1) * (68719476736) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (2178216241) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (17425729933)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (17425729933) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0271 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((49025154977 : Int) * (274877906944) - (17237731067) * (549755813888)) * (549755813888) = (14549692843) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (49025154977) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (17237731067) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (14549692843) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((98050309959 : Int) * (549755813888) - (34475462121) * (1099511627776)) * (1099511627776) = (29099385717) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (98050309959) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (34475462121) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (29099385717) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (14549692843) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (29099385717) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (14549692843)) * (8246337208320000000000) = (62681622716157647279) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (14549692843) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (62681622716157647279) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (29099385717)) * (5497558138880000000000) = (41787748521955529467) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (29099385717) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (41787748521955529467) (5497558138880000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (62681622716157647279) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (41787748521955529467) (5497558138880000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0324 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((34475462121 : Int) * (549755813888) - (22303365667) * (549755813888)) * (274877906944) = (6086048227) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (34475462121) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (22303365667) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (6086048227) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((17237731067 : Int) * (1099511627776) - (44606731177) * (274877906944)) * (1099511627776) = (24344193091) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (17237731067) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (44606731177) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (24344193091) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (6086048227) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (24344193091) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (6086048227)) * (103079215104000000000000) = (1259441552797134930083) * (375000000000) * (274877906944) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (6086048227) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1259441552797134930083) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (24344193091)) * (412316860416000000000000) = (5037766249058401339139) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (24344193091) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (5037766249058401339139) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1259441552797134930083) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5037766249058401339139) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((44606731177 : Int) * (137438953472) - (2971106671) * (1099511627776)) * (1099511627776) = (20837877809) * (1099511627776) * (137438953472) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (44606731177) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2971106671) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (20837877809) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((22303365667 : Int) * (1099511627776) - (23768853361) * (549755813888)) * (1099511627776) = (20837877973) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (22303365667) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (23768853361) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20837877973) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20837877809) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (20837877973) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (20837877809)) * (8246337208320000000000) = (108712955514714873133) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (20837877809) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (108712955514714873133) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (20837877973)) * (8246337208320000000000) = (108712956370316622401) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (20837877973) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (108712956370316622401) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (108712955514714873133) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (108712956370316622401) (8246337208320000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0427 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0428 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0429 : ((23768853361 : Int) * (274877906944) - (1243778757) * (1099511627776)) * (1099511627776) = (18793738333) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (23768853361) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1243778757) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (18793738333) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((2971106671 : Int) * (68719476736) - (310944689) * (137438953472)) * (137438953472) = (2349217293) * (137438953472) * (68719476736) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (2971106671) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (310944689) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (2349217293) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18793738333) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2349217293) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (18793738333)) * (103079215104000000000000) = (1511292858699908487823) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18793738333) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1511292858699908487823) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (2349217293)) * (4294967296000000000000) = (62970535816019591861) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2349217293) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (62970535816019591861) (4294967296000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1511292858699908487823) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (62970535816019591861) (4294967296000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((310944689 : Int) * (1099511627776) - (-13372894293) * (68719476736)) * (1099511627776) = (18348009317) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (310944689) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-13372894293) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (18348009317) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((1243778757 : Int) * (1099511627776) - (-13372894297) * (274877906944)) * (1099511627776) = (18348009325) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (1243778757) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-13372894297) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (18348009325) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18348009317) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (18348009325) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (18348009317)) * (103079215104000000000000) = (1720125873450401990683) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18348009317) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1720125873450401990683) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (18348009325)) * (4123168604160000000000) = (68805034968016079627) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18348009325) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (68805034968016079627) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1720125873450401990683) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (68805034968016079627) (4123168604160000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0533 : ((-13372894297 : Int) * (1099511627776) - (-32904521921) * (1099511627776)) * (137438953472) = (2441453453) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-13372894297) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-32904521921) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2441453453) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-13372894293 : Int) * (549755813888) - (-16452261097) * (1099511627776)) * (1099511627776) = (19531627901) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-13372894293) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-16452261097) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (19531627901) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2441453453) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (19531627901) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (2441453453)) * (12884901888000000000000) = (228886261216308546547) * (93750000000) * (137438953472) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (2441453453) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (228886261216308546547) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (19531627901)) * (103079215104000000000000) = (1831090115699218372099) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (19531627901) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1831090115699218372099) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (228886261216308546547) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1831090115699218372099) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0577 : ((1502642237289 : Int) * (1099511627776) - (575670534437) * (1099511627776)) * (274877906944) = (231742925713) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1502642237289) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (575670534437) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (231742925713) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((1502642237295 : Int) * (34359738368) - (17989704201) * (1099511627776)) * (1099511627776) = (926971702863) * (1099511627776) * (34359738368) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (1502642237295) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (17989704201) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (926971702863) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (231742925713) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (926971702863) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (231742925713)) * (51539607552000000000000) = (33813411175176371058983) * (187500000000) * (274877906944) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (231742925713) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (33813411175176371058983) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (926971702863)) * (68719476736000000000000) = (45084548234103494928211) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (926971702863) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (45084548234103494928211) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (33813411175176371058983) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (45084548234103494928211) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((1396269213779 : Int) * (1099511627776) - (1502642237295) * (549755813888)) * (1099511627776) = (1289896190263) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1396269213779) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1502642237295) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1289896190263) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((2792538427567 : Int) * (1099511627776) - (1502642237289) * (1099511627776)) * (549755813888) = (644948095139) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (2792538427567) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1502642237289) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (644948095139) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1289896190263) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (644948095139) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (1289896190263)) * (329853488332800000000000) = (84111379967906085563803) * (300000000000) * (1099511627776) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1289896190263) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (84111379967906085563803) (329853488332800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (644948095139)) * (164926744166400000000000) = (42055689984442101788759) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (644948095139) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (42055689984442101788759) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (84111379967906085563803) (329853488332800000000000)), (Li2Lean.P0.Q11Data.N3.frac (42055689984442101788759) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0662 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0663 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0664 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0665 : ((2183128705957 : Int) * (1099511627776) - (2792538427567) * (549755813888)) * (1099511627776) = (1573718984347) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2183128705957) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2792538427567) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1573718984347) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((4366257415771 : Int) * (549755813888) - (1396269213779) * (1099511627776)) * (1099511627776) = (1573718988213) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (4366257415771) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1396269213779) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1573718988213) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F03.g q11EdgeS005G009082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1573718984347) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1573718988213) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1573718984347)) * (549755813888000000000000) = (3508100665009158546383) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1573718984347) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3508100665009158546383) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1573718988213)) * (549755813888000000000000) = (3508100673627162971457) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1573718988213) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3508100673627162971457) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F03.g q11EdgeS005G009082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3508100665009158546383) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3508100673627162971457) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0709 : ((6169347317621 : Int) * (1099511627776) - (4366257415771) * (1099511627776)) * (549755813888) = (901544950925) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (6169347317621) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (4366257415771) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (901544950925) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((3084673658815 : Int) * (549755813888) - (2183128705957) * (549755813888)) * (274877906944) = (450772476429) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (3084673658815) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2183128705957) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (450772476429) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F04.g q11EdgeS005G009082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (901544950925) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (450772476429) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (901544950925)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (901544950925) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (450772476429)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (450772476429) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F04.g q11EdgeS005G009082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (690819861362030366720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (5526558890896242933760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((366211414273 : Int) * (690819861362030366720000000000000000000000000) - (2484627451904942479496203181805155718423510333) * (549755813888)) * (5526558890896242933760000000000000000000000000) = (-16195587065786855239507798981860812855542379539) * (549755813888) * (690819861362030366720000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (366211414273) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (2484627451904942479496203181805155718423510333) (690819861362030366720000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16195587065786855239507798981860812855542379539) (5526558890896242933760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (88424942254339886940160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (88424942254339886940160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((22888213401 : Int) * (88424942254339886940160000000000000000000000000) - (318032313728928257766940693812666037297154139031) * (34359738368)) * (88424942254339886940160000000000000000000000000) = (-259129392914684607508870282969770529484654139031) * (34359738368) * (88424942254339886940160000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (22888213401) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (318032313728928257766940693812666037297154139031) (88424942254339886940160000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-259129392914684607508870282969770529484654139031) (88424942254339886940160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082E0.g q11EdgeS005G009082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-16195587065786855239507798981860812855542379539) (5526558890896242933760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-259129392914684607508870282969770529484654139031) (88424942254339886940160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (289419254677) * (1)) * (103079215104000000000000) = (289419254677) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (5153960755200000000000) + (14470962737) * (1)) * (5153960755200000000000) = (14470962737) * (1) * (5153960755200000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((289419254677 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (289419254677) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((14470962737 : Int) * (1) + (0) * (5153960755200000000000)) * (5153960755200000000000) = (14470962737) * (5153960755200000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((289419254677 : Int) * (8246337208320000000000) + (62681622716157647279) * (103079215104000000000000)) * (206158430208000000000000) = (1567040568482779691329) * (103079215104000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (289419254677) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (62681622716157647279) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1567040568482779691329) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (5153960755200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (5497558138880000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((14470962737 : Int) * (5497558138880000000000) + (41787748521955529467) * (5153960755200000000000)) * (82463372083200000000000) = (626816228060868345797) * (5153960755200000000000) * (5497558138880000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (14470962737) (5153960755200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (41787748521955529467) (5497558138880000000000)) = (Li2Lean.P0.Q11Data.N3.frac (626816228060868345797) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1567040568482779691329) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (626816228060868345797) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((1567040568482779691329 : Int) * (103079215104000000000000) + (1259441552797134930083) * (206158430208000000000000)) * (41231686041600000000000) = (817184734815409910299) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (1567040568482779691329) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1259441552797134930083) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (817184734815409910299) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((626816228060868345797 : Int) * (412316860416000000000000) + (5037766249058401339139) * (82463372083200000000000)) * (34359738368000000000000) = (680987282446895255677) * (82463372083200000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (626816228060868345797) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (5037766249058401339139) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (680987282446895255677) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (817184734815409910299) (41231686041600000000000)), (Li2Lean.P0.Q11Data.N3.frac (680987282446895255677) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((817184734815409910299 : Int) * (8246337208320000000000) + (108712955514714873133) * (41231686041600000000000)) * (3435973836800000000000) = (113395792699082022997) * (41231686041600000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (817184734815409910299) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (108712955514714873133) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (113395792699082022997) (3435973836800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((680987282446895255677 : Int) * (8246337208320000000000) + (108712956370316622401) * (34359738368000000000000)) * (206158430208000000000000) = (6803747603939287094087) * (34359738368000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (680987282446895255677) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (108712956370316622401) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (6803747603939287094087) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (113395792699082022997) (3435973836800000000000)), (Li2Lean.P0.Q11Data.N3.frac (6803747603939287094087) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (3435973836800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((113395792699082022997 : Int) * (103079215104000000000000) + (1511292858699908487823) * (3435973836800000000000)) * (103079215104000000000000) = (4913166639672369177733) * (3435973836800000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (113395792699082022997) (3435973836800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1511292858699908487823) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4913166639672369177733) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (4294967296000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((6803747603939287094087 : Int) * (4294967296000000000000) + (62970535816019591861) * (206158430208000000000000)) * (41231686041600000000000) = (1965266664621645500683) * (206158430208000000000000) * (4294967296000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (6803747603939287094087) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (62970535816019591861) (4294967296000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1965266664621645500683) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4913166639672369177733) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1965266664621645500683) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((4913166639672369177733 : Int) * (103079215104000000000000) + (1720125873450401990683) * (103079215104000000000000)) * (3221225472000000000000) = (207290391035086599013) * (103079215104000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (4913166639672369177733) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1720125873450401990683) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (207290391035086599013) (3221225472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((1965266664621645500683 : Int) * (4123168604160000000000) + (68805034968016079627) * (41231686041600000000000)) * (13743895347200000000000) = (884439004767268765651) * (41231686041600000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (1965266664621645500683) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (68805034968016079627) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (884439004767268765651) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (207290391035086599013) (3221225472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (884439004767268765651) (13743895347200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (3221225472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((207290391035086599013 : Int) * (12884901888000000000000) + (228886261216308546547) * (3221225472000000000000)) * (12884901888000000000000) = (1058047825356654942599) * (3221225472000000000000) * (12884901888000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (207290391035086599013) (3221225472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (228886261216308546547) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1058047825356654942599) (12884901888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((884439004767268765651 : Int) * (103079215104000000000000) + (1831090115699218372099) * (13743895347200000000000)) * (206158430208000000000000) = (16928765302907468228963) * (13743895347200000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (884439004767268765651) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1831090115699218372099) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16928765302907468228963) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1058047825356654942599) (12884901888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (16928765302907468228963) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (12884901888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (1058047825356654942599)) * (6442450944000000000000) = (1058047825356654942599) * (1) * (12884901888000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1058047825356654942599) (12884901888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1058047825356654942599) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (16928765302907468228963)) * (103079215104000000000000) = (16928765302907468228963) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (16928765302907468228963) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16928765302907468228963) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1058047825356654942599) (6442450944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (16928765302907468228963) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (5526558890896242933760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (4244397228208314573127680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-16195587065786855239507798981860812855542379539 : Int) * (103079215104000000000000) - (16928765302907468228963) * (5526558890896242933760000000000000000000000000)) * (4244397228208314573127680000000000000000000000000) = (-13135270932961125283815817220890765734368803345327) * (5526558890896242933760000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-16195587065786855239507798981860812855542379539) (5526558890896242933760000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (16928765302907468228963) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-13135270932961125283815817220890765734368803345327) (4244397228208314573127680000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (88424942254339886940160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (33159353345377457602560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-259129392914684607508870282969770529484654139031 : Int) * (6442450944000000000000) - (1058047825356654942599) * (88424942254339886940160000000000000000000000000)) * (33159353345377457602560000000000000000000000000) = (-102619304080775989452354523707147698482129823621) * (88424942254339886940160000000000000000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-259129392914684607508870282969770529484654139031) (88424942254339886940160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (1058047825356654942599) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-102619304080775989452354523707147698482129823621) (33159353345377457602560000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082E0.g q11EdgeS005G009082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-13135270932961125283815817220890765734368803345327) (4244397228208314573127680000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-102619304080775989452354523707147698482129823621) (33159353345377457602560000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (51539607552000000000000) + (33813411175176371058983) * (1)) * (51539607552000000000000) = (33813411175176371058983) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (33813411175176371058983) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (33813411175176371058983) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (68719476736000000000000) + (45084548234103494928211) * (1)) * (68719476736000000000000) = (45084548234103494928211) * (1) * (68719476736000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (45084548234103494928211) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (45084548234103494928211) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (33813411175176371058983) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (45084548234103494928211) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (329853488332800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((33813411175176371058983 : Int) * (329853488332800000000000) + (84111379967906085563803) * (51539607552000000000000)) * (549755813888000000000000) = (500862019148391433902157) * (51539607552000000000000) * (329853488332800000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (33813411175176371058983) (51539607552000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (84111379967906085563803) (329853488332800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (500862019148391433902157) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((45084548234103494928211 : Int) * (164926744166400000000000) + (42055689984442101788759) * (68719476736000000000000)) * (824633720832000000000000) = (751293028731452448082327) * (68719476736000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (45084548234103494928211) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (42055689984442101788759) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (751293028731452448082327) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (500862019148391433902157) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (751293028731452448082327) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((500862019148391433902157 : Int) * (549755813888000000000000) + (3508100665009158546383) * (549755813888000000000000)) * (27487790694400000000000) = (25218505990670029622427) * (549755813888000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (500862019148391433902157) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3508100665009158546383) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (25218505990670029622427) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (65970697666560000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((751293028731452448082327 : Int) * (549755813888000000000000) + (3508100673627162971457) * (824633720832000000000000)) * (65970697666560000000000) = (60524414379351455403161) * (824633720832000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (751293028731452448082327) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3508100673627162971457) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (60524414379351455403161) (65970697666560000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F03.g q11EdgeS005G009082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25218505990670029622427) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (60524414379351455403161) (65970697666560000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((25218505990670029622427 : Int) * (1) + (0) * (27487790694400000000000)) * (27487790694400000000000) = (25218505990670029622427) * (27487790694400000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (25218505990670029622427) (27487790694400000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (25218505990670029622427) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (65970697666560000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (65970697666560000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((60524414379351455403161 : Int) * (1) + (0) * (65970697666560000000000)) * (65970697666560000000000) = (60524414379351455403161) * (65970697666560000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (60524414379351455403161) (65970697666560000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (60524414379351455403161) (65970697666560000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F03.g q11EdgeS005G009082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F04.g q11EdgeS005G009082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25218505990670029622427) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (60524414379351455403161) (65970697666560000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (4244397228208314573127680000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (65970697666560000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (67910355651333033170042880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-13135270932961125283815817220890765734368803345327 : Int) * (65970697666560000000000) - (60524414379351455403161) * (4244397228208314573127680000000000000000000000000)) * (67910355651333033170042880000000000000000000000000) = (-272468276699602981594798508590596496047050511728357) * (4244397228208314573127680000000000000000000000000) * (65970697666560000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-13135270932961125283815817220890765734368803345327) (4244397228208314573127680000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (60524414379351455403161) (65970697666560000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-272468276699602981594798508590596496047050511728357) (67910355651333033170042880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (33159353345377457602560000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (16977588912833258292510720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-102619304080775989452354523707147698482129823621 : Int) * (27487790694400000000000) - (25218505990670029622427) * (33159353345377457602560000000000000000000000000)) * (16977588912833258292510720000000000000000000000000) = (-68117069131964890121714032543911024453715948209577) * (33159353345377457602560000000000000000000000000) * (27487790694400000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-102619304080775989452354523707147698482129823621) (33159353345377457602560000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (25218505990670029622427) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-68117069131964890121714032543911024453715948209577) (16977588912833258292510720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082E0.g q11EdgeS005G009082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F03.g q11EdgeS005G009082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F04.g q11EdgeS005G009082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-272468276699602981594798508590596496047050511728357) (67910355651333033170042880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-68117069131964890121714032543911024453715948209577) (16977588912833258292510720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (137438953472) - (-20792912701) * (51539607552000000000000)) * (51539607552000000000000) = (12259355833300458314171) * (51539607552000000000000) * (137438953472) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-20792912701) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (12259355833300458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-166343301687) * (103079215104000000000000)) * (103079215104000000000000) = (24518711674091719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-166343301687) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (24518711674091719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G009082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12259355833300458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (24518711674091719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (12259355833300458314171)) * (25769803776000000000000) = (12259355833300458314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (12259355833300458314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12259355833300458314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (24518711674091719454039)) * (51539607552000000000000) = (24518711674091719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (24518711674091719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24518711674091719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G009082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12259355833300458314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (24518711674091719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (67910355651333033170042880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (67910355651333033170042880000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-272468276699602981594798508590596496047050511728357 : Int) * (51539607552000000000000) - (24518711674091719454039) * (67910355651333033170042880000000000000000000000000)) * (67910355651333033170042880000000000000000000000000) = (-304774972636705560927843682589314943456073949228357) * (67910355651333033170042880000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-272468276699602981594798508590596496047050511728357) (67910355651333033170042880000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (24518711674091719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-304774972636705560927843682589314943456073949228357) (67910355651333033170042880000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (16977588912833258292510720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (16977588912833258292510720000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-68117069131964890121714032543911024453715948209577 : Int) * (25769803776000000000000) - (12259355833300458314171) * (16977588912833258292510720000000000000000000000000)) * (16977588912833258292510720000000000000000000000000) = (-76193743113773000236681989717882582168930791959577) * (16977588912833258292510720000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-68117069131964890121714032543911024453715948209577) (16977588912833258292510720000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (12259355833300458314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-76193743113773000236681989717882582168930791959577) (16977588912833258292510720000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082E0.g q11EdgeS005G009082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F03.g q11EdgeS005G009082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F04.g q11EdgeS005G009082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G009082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-304774972636705560927843682589314943456073949228357) (67910355651333033170042880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-76193743113773000236681989717882582168930791959577) (16977588912833258292510720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G009082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-304774972636705560927843682589314943456073949228357) (67910355651333033170042880000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-76193743113773000236681989717882582168930791959577) (16977588912833258292510720000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G009082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082E0.g q11EdgeS005G009082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F03.g q11EdgeS005G009082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F04.g q11EdgeS005G009082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G009082FS48.v))) q11EdgeS005G009082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082E0.g q11EdgeS005G009082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G009082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F00.g q11EdgeS005G009082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P00.g q11EdgeS005G009082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P01.g q11EdgeS005G009082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P02.g q11EdgeS005G009082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P03.g q11EdgeS005G009082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P04.g q11EdgeS005G009082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P05.g q11EdgeS005G009082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P06.g q11EdgeS005G009082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082P07.g q11EdgeS005G009082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F01.g q11EdgeS005G009082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F02.g q11EdgeS005G009082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F03.g q11EdgeS005G009082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G009082F04.g q11EdgeS005G009082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G009082FS48.v))) = q11EdgeS005G009082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G009082DCore_exact : q11DIcore q11EdgeS005G009082Xp q11EdgeS005G009082Yp q11EdgeS005G009082PE q11EdgeS005G009082FE q11EdgeS005G009082E0 q11EdgeS005G009082E2 q11LiteralS005G009082FS48 = q11EdgeS005G009082D := by
  refine q11DICore082_exact q11EdgeS005G009082Xp q11EdgeS005G009082Yp q11EdgeS005G009082PE q11EdgeS005G009082FE q11EdgeS005G009082E0 q11EdgeS005G009082E2 q11LiteralS005G009082FS48 q11EdgeGlobals082L11 q11EdgeS005G009082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G009082Xp = N3.frac (-43002065369025000) (33731438543067889) := by simp only [q11EdgeS005G009082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G009082Yp = N3.frac (-568249426362546581) (6746287708613577800) := by simp only [q11EdgeS005G009082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G009082FS48.c0 = N3.frac (-20478058033349400939085966030727317782904286083933649396679976854685527800709877380393517218362739959008167646449905827337665324484835370997952403803463226720844425944451754333572321785063182636477961418135961668931435030847472674739365895423536034908139023918155988594458226426799779404218671806812458989958725660009961907126035293836994164969165659265102667569177046942905044661768053276130968022362401739298680866894372497186561821832181569500871499376905397100002367142055568922031124745875456178301184112097460197506601849308319397287807175805451108543918360820557997132435719616571852484322777943045431146306802642120864218229107621371989532054477158466557353021190854192773984107366001302628590310112125847540542743401565484474724327887474093522237316751833256722690722735266797841713919) (22165290122889129674578108727209980986600207339867250027986361747576821471094475940576597864998283646004229518796565262819693879068565187815724476459983822711477963771614039437267302207684483498530277514014074867715979715003286375192542437954337886504531398591571367170682876361337945149753969456845280691597115969966558483738788128389823248305151810932611256971482104932408744414961763792597954165066218157831660851301413437283260735705840566159563298787664671869954482286637273671526868636586212260363430743274740339756777570520543052825902784174193917922048964754469756821431376528291846212534706831525578610123378613023768465599583351023223404801890826252140757333907923588858764580760164812522698935560685701762787797839757459007687804046095274156013159918772974160521765264733202158286081) := by simp only [q11LiteralS005G009082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G009082FS48.c1 = N3.frac (336159596078455632682351894584567010026192634247892099966569745198339950954757374085062589742293006755998975398233085146664190275462594517467850522803101448577946808608315455262942537577106738480222025575809885647953190935216226941322227256577693107832010342418153410985280570435176782005429138918698417620293163141244841636199011727979680736224597767686909418617893948310451136338800222894478037144508962405969215598854481203083005482211856448499799435047538116532505403086335714465034226021629801758861409402131891590621156098678487183162849322312308677284901579215675671504508170977678576364088241400252748596629367008687265226459709763183280665679929832538984427722209303274608299565900720203828926830967092643302874803332255098753762421969395306852690635986358913391363358604070642886635659424856133246991) (747667121569504374601941884109532858729084958794988959573533239067703598736187408969202763744344420258130504009796385620092726991002146913751448408766416233548818397401038986676651413805274017344949178688932309647511326064362379554708343146501585572454392007382332461635360423870788847866125824062147323540648423117842637865535256306981859034086113931262720580335932971776359679810833522314487828408577697826641522629809722552288696045950250071653968754970463878465026274367666646832138056260528307766471380325552527284518861034660294377867611390177712863066782770145979668942483699976819266007250984889650078531977543338994491446293326068806946558951807109648172544497623238432971091987340692264783762766314140503986582758789060791351206220846062396645179459766499027278692520284003796015879371825143866753009) := by simp only [q11LiteralS005G009082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G009082FS48.s0 = N3.frac (-8482288925438727046892488645772204316863684790235345656818252399192821012984923414837552951129616864289190131443567135722664993628885601714506673150130915344892003101161201377602511871784478508923107978508157434899149318791461609861868205674228768464211322395025375175283301759475535333246556974711053398134086450144304605970421100537467485335112879203513084730870565885573027791680600289146979426951964396059439195404889306755765838530913349078817318941990906265229007135970044055941346170089863027368110565420012660832494278860436308680581897219381818563994192430579366836114340999111633727729542739531272070384858650014686588975636320549584912835017312024153591771455893326360397796293461536998037915909078458441153039682329516512354640174432683763737350351841615507314271646960916000000000) (22165290122889129674578108727209980986600207339867250027986361747576821471094475940576597864998283646004229518796565262819693879068565187815724476459983822711477963771614039437267302207684483498530277514014074867715979715003286375192542437954337886504531398591571367170682876361337945149753969456845280691597115969966558483738788128389823248305151810932611256971482104932408744414961763792597954165066218157831660851301413437283260735705840566159563298787664671869954482286637273671526868636586212260363430743274740339756777570520543052825902784174193917922048964754469756821431376528291846212534706831525578610123378613023768465599583351023223404801890826252140757333907923588858764580760164812522698935560685701762787797839757459007687804046095274156013159918772974160521765264733202158286081) := by simp only [q11LiteralS005G009082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G009082FS48.s1 = N3.frac (-667834448527775175336466404669453247130808258623111554483695983150099815849016060848586935212620105557258812967855038766383447460052516948263262872861127519112747691646593890289014028801374854189333149038269719342829449587462323294096936881795691208457719571060734159441039312002960781134080855293386795145657156875903373615428172264441125652254895740521112067351232568359059658056599857438654379125089571392018288432926203561438547056030984423180427883990004499316716296093319278277854756396028264198504153488211505054771795101436539168842472604056710573362740653189245787413928194347393406259683925544246886712194763562616432360468101536595510219349676756959906774532762905646779835543060627308192644165619920726057940428193747536077397801515077059314397661579854384460511777638132312419240209089794250000000) (747667121569504374601941884109532858729084958794988959573533239067703598736187408969202763744344420258130504009796385620092726991002146913751448408766416233548818397401038986676651413805274017344949178688932309647511326064362379554708343146501585572454392007382332461635360423870788847866125824062147323540648423117842637865535256306981859034086113931262720580335932971776359679810833522314487828408577697826641522629809722552288696045950250071653968754970463878465026274367666646832138056260528307766471380325552527284518861034660294377867611390177712863066782770145979668942483699976819266007250984889650078531977543338994491446293326068806946558951807109648172544497623238432971091987340692264783762766314140503986582758789060791351206220846062396645179459766499027278692520284003796015879371825143866753009) := by simp only [q11LiteralS005G009082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G009082FS48.v.lo = N3.frac (-166343301687) (1099511627776) := by simp only [q11LiteralS005G009082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G009082FS48.v.hi = N3.frac (-20792912701) (137438953472) := by simp only [q11LiteralS005G009082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G009082FS48.d.lo = N3.frac (137689794523) (549755813888) := by simp only [q11LiteralS005G009082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G009082FS48.d.hi = N3.frac (275379589893) (1099511627776) := by simp only [q11LiteralS005G009082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G009082P00.g.lo = N3.frac (174247377631) (1099511627776) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G009082P00.g.hi = N3.frac (174247377635) (1099511627776) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G009082P00.l.lo = N3.frac (716485212893) (2199023255552) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G009082P00.l.hi = N3.frac (716485212895) (2199023255552) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G009082P00.a.lo = N3.frac (330786480949) (549755813888) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G009082P00.a.hi = N3.frac (165393240475) (274877906944) := by simp only [q11EdgeS005G009082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G009082PE.getD 0 dflt).g.lo = q11EdgeS005G009082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G009082PE.getD 0 dflt).g.lo = N3.frac (174247377631) (1099511627776) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G009082PE.getD 0 dflt).g.hi = q11EdgeS005G009082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G009082PE.getD 0 dflt).g.hi = N3.frac (174247377635) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G009082PE.getD 0 dflt).l.lo = q11EdgeS005G009082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G009082PE.getD 0 dflt).l.lo = N3.frac (716485212893) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G009082PE.getD 0 dflt).l.hi = q11EdgeS005G009082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G009082PE.getD 0 dflt).l.hi = N3.frac (716485212895) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G009082PE.getD 0 dflt).a.lo = q11EdgeS005G009082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G009082PE.getD 0 dflt).a.lo = N3.frac (330786480949) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G009082PE.getD 0 dflt).a.hi = q11EdgeS005G009082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G009082PE.getD 0 dflt).a.hi = N3.frac (165393240475) (274877906944) := hBridge33.trans hBridge22
  have hInt35 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-43002065369025000 : Int) * 1 < (0 : Int) * 33731438543067889 := by decide +kernel
  have hBridge38 : q11EdgeS005G009082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-43002065369025000 : Int) * (716485212895 : Int) * (9272027224928670128816521216 : Int) = (-3851292995106322982947171875 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) = N3.frac (-3851292995106322982947171875) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-43002065369025000 : Int) * (716485212893 : Int) * (9272027224928670128816521216 : Int) = (-3851292995095572466604915625 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) = N3.frac (-3851292995095572466604915625) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (6746287708613577800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-568249426362546581 : Int) * 1 < (0 : Int) * 6746287708613577800 := by decide +kernel
  have hBridge52 : q11EdgeS005G009082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (74176217799429361030532169728 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-568249426362546581 : Int) * (165393240475 : Int) * (74176217799429361030532169728 : Int) = (-3759384560966458848188882639 : Int) * 6746287708613577800 * 274877906944 := by decide +kernel
  have hBridge57 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi) = N3.frac (-3759384560966458848188882639) (74176217799429361030532169728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-568249426362546581 : Int) * (330786480949 : Int) * (3708810889971468051526608486400 : Int) = (-187969228047754692983081585369 : Int) * 6746287708613577800 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo) = N3.frac (-187969228047754692983081585369) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (74176217799429361030532169728 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (74176217799429361030532169728 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-3851292995106322982947171875 : Int) * 74176217799429361030532169728 + (-3759384560966458848188882639 : Int) * 9272027224928670128816521216) * (74176217799429361030532169728 : Int) = (-34569728521817042711766257639 : Int) * 9272027224928670128816521216 * 74176217799429361030532169728 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) = N3.frac (-34569728521817042711766257639) (74176217799429361030532169728) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-3851292995095572466604915625 : Int) * 3708810889971468051526608486400 + (-187969228047754692983081585369 : Int) * 9272027224928670128816521216) * (3708810889971468051526608486400 : Int) = (-1728486426085983679625047835369 : Int) * 9272027224928670128816521216 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) = N3.frac (-1728486426085983679625047835369) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G009082P01.g.lo = N3.frac (132901769815) (1099511627776) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G009082P01.g.hi = N3.frac (33225442455) (274877906944) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G009082P01.l.lo = N3.frac (303962074297) (1099511627776) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G009082P01.l.hi = N3.frac (607924148597) (2199023255552) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G009082P01.a.lo = N3.frac (287774752491) (549755813888) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G009082P01.a.hi = N3.frac (71943688123) (137438953472) := by simp only [q11EdgeS005G009082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G009082PE.getD 1 dflt).g.lo = q11EdgeS005G009082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G009082PE.getD 1 dflt).g.lo = N3.frac (132901769815) (1099511627776) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G009082PE.getD 1 dflt).g.hi = q11EdgeS005G009082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G009082PE.getD 1 dflt).g.hi = N3.frac (33225442455) (274877906944) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G009082PE.getD 1 dflt).l.lo = q11EdgeS005G009082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G009082PE.getD 1 dflt).l.lo = N3.frac (303962074297) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G009082PE.getD 1 dflt).l.hi = q11EdgeS005G009082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G009082PE.getD 1 dflt).l.hi = N3.frac (607924148597) (2199023255552) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G009082PE.getD 1 dflt).a.lo = q11EdgeS005G009082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G009082PE.getD 1 dflt).a.lo = N3.frac (287774752491) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G009082PE.getD 1 dflt).a.hi = q11EdgeS005G009082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G009082PE.getD 1 dflt).a.hi = N3.frac (71943688123) (137438953472) := hBridge89.trans hBridge78
  have hInt91 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-43002065369025000 : Int) * (607924148597 : Int) * (9272027224928670128816521216 : Int) = (-3267749247172132717625990625 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge95 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) = N3.frac (-3267749247172132717625990625) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-43002065369025000 : Int) * (303962074297 : Int) * (4636013612464335064408260608 : Int) = (-1633874623578003471556303125 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge100 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) = N3.frac (-1633874623578003471556303125) (4636013612464335064408260608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-568249426362546581 : Int) * (71943688123 : Int) * (927202722492867012881652121600 : Int) = (-40881959506300705551523957463 : Int) * 6746287708613577800 * 137438953472 := by decide +kernel
  have hBridge105 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi) = N3.frac (-40881959506300705551523957463) (927202722492867012881652121600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-568249426362546581 : Int) * (287774752491 : Int) * (3708810889971468051526608486400 : Int) = (-163527838024634572779733283271 : Int) * 6746287708613577800 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo) = N3.frac (-163527838024634572779733283271) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (71323286345605154837050163200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-3267749247172132717625990625 : Int) * 927202722492867012881652121600 + (-40881959506300705551523957463 : Int) * 9272027224928670128816521216) * (71323286345605154837050163200 : Int) = (-28281298786424152101086386151 : Int) * 9272027224928670128816521216 * 927202722492867012881652121600 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) = N3.frac (-28281298786424152101086386151) (71323286345605154837050163200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-1633874623578003471556303125 : Int) * 3708810889971468051526608486400 + (-163527838024634572779733283271 : Int) * 4636013612464335064408260608) * (3708810889971468051526608486400 : Int) = (-1470627536887037350024775783271 : Int) * 4636013612464335064408260608 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) = N3.frac (-1470627536887037350024775783271) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G009082P02.g.lo = N3.frac (49025154977) (549755813888) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G009082P02.g.hi = N3.frac (98050309959) (1099511627776) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G009082P02.l.lo = N3.frac (254647444223) (1099511627776) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G009082P02.l.hi = N3.frac (509294888451) (2199023255552) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G009082P02.a.lo = N3.frac (481006819207) (1099511627776) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G009082P02.a.hi = N3.frac (481006819209) (1099511627776) := by simp only [q11EdgeS005G009082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G009082PE.getD 2 dflt).g.lo = q11EdgeS005G009082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G009082PE.getD 2 dflt).g.lo = N3.frac (49025154977) (549755813888) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G009082PE.getD 2 dflt).g.hi = q11EdgeS005G009082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G009082PE.getD 2 dflt).g.hi = N3.frac (98050309959) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G009082PE.getD 2 dflt).l.lo = q11EdgeS005G009082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G009082PE.getD 2 dflt).l.lo = N3.frac (254647444223) (1099511627776) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G009082PE.getD 2 dflt).l.hi = q11EdgeS005G009082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G009082PE.getD 2 dflt).l.hi = N3.frac (509294888451) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G009082PE.getD 2 dflt).a.lo = q11EdgeS005G009082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G009082PE.getD 2 dflt).a.lo = N3.frac (481006819207) (1099511627776) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G009082PE.getD 2 dflt).a.hi = q11EdgeS005G009082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G009082PE.getD 2 dflt).a.hi = N3.frac (481006819209) (1099511627776) := hBridge137.trans hBridge126
  have hInt139 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-43002065369025000 : Int) * (509294888451 : Int) * (9272027224928670128816521216 : Int) = (-2737591510660024690703784375 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) = N3.frac (-2737591510660024690703784375) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-43002065369025000 : Int) * (254647444223 : Int) * (4636013612464335064408260608 : Int) = (-1368795755316574199924071875 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge148 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) = N3.frac (-1368795755316574199924071875) (4636013612464335064408260608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-568249426362546581 : Int) * (481006819209 : Int) * (7417621779942936103053216972800 : Int) = (-273331849091987401775908074429 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge153 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi) = N3.frac (-273331849091987401775908074429) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-568249426362546581 : Int) * (481006819207 : Int) * (7417621779942936103053216972800 : Int) = (-273331849090850902923182981267 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge158 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo) = N3.frac (-273331849090850902923182981267) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-2737591510660024690703784375 : Int) * 7417621779942936103053216972800 + (-273331849091987401775908074429 : Int) * 9272027224928670128816521216) * (7417621779942936103053216972800 : Int) = (-2463405057620007154338935574429 : Int) * 9272027224928670128816521216 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) = N3.frac (-2463405057620007154338935574429) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-1368795755316574199924071875 : Int) * 7417621779942936103053216972800 + (-273331849090850902923182981267 : Int) * 4636013612464335064408260608) * (7417621779942936103053216972800 : Int) = (-2463405057597369622801697981267 : Int) * 4636013612464335064408260608 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) = N3.frac (-2463405057597369622801697981267) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G009082P03.g.lo = N3.frac (34475462121) (549755813888) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G009082P03.g.hi = N3.frac (17237731067) (274877906944) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G009082P03.l.lo = N3.frac (424544115713) (2199023255552) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G009082P03.l.hi = N3.frac (424544115823) (2199023255552) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G009082P03.a.lo = N3.frac (378218939285) (1099511627776) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G009082P03.a.hi = N3.frac (378218939287) (1099511627776) := by simp only [q11EdgeS005G009082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G009082PE.getD 3 dflt).g.lo = q11EdgeS005G009082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G009082PE.getD 3 dflt).g.lo = N3.frac (34475462121) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G009082PE.getD 3 dflt).g.hi = q11EdgeS005G009082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G009082PE.getD 3 dflt).g.hi = N3.frac (17237731067) (274877906944) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G009082PE.getD 3 dflt).l.lo = q11EdgeS005G009082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G009082PE.getD 3 dflt).l.lo = N3.frac (424544115713) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G009082PE.getD 3 dflt).l.hi = q11EdgeS005G009082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G009082PE.getD 3 dflt).l.hi = N3.frac (424544115823) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G009082PE.getD 3 dflt).a.lo = q11EdgeS005G009082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G009082PE.getD 3 dflt).a.lo = N3.frac (378218939285) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G009082PE.getD 3 dflt).a.hi = q11EdgeS005G009082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G009082PE.getD 3 dflt).a.hi = N3.frac (378218939287) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-43002065369025000 : Int) * (424544115823 : Int) * (9272027224928670128816521216 : Int) = (-2282034227581945854572821875 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) = N3.frac (-2282034227581945854572821875) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-43002065369025000 : Int) * (424544115713 : Int) * (9272027224928670128816521216 : Int) = (-2282034226990667455748728125 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) = N3.frac (-2282034226990667455748728125) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-568249426362546581 : Int) * (378218939287 : Int) * (7417621779942936103053216972800 : Int) = (-214922695289288582569948427747 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi) = N3.frac (-214922695289288582569948427747) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-568249426362546581 : Int) * (378218939285 : Int) * (1483524355988587220610643394560 : Int) = (-42984539057630416743444666917 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo) = N3.frac (-42984539057630416743444666917) (1483524355988587220610643394560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-2282034227581945854572821875 : Int) * 7417621779942936103053216972800 + (-214922695289288582569948427747 : Int) * 9272027224928670128816521216) * (7417621779942936103053216972800 : Int) = (-2040550077354845266228205927747 : Int) * 9272027224928670128816521216 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) = N3.frac (-2040550077354845266228205927747) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-2282034226990667455748728125 : Int) * 1483524355988587220610643394560 + (-42984539057630416743444666917 : Int) * 9272027224928670128816521216) * (1483524355988587220610643394560 : Int) = (-408110015376137209663241166917 : Int) * 9272027224928670128816521216 * 1483524355988587220610643394560 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) = N3.frac (-408110015376137209663241166917) (1483524355988587220610643394560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G009082P04.g.lo = N3.frac (44606731177) (1099511627776) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G009082P04.g.hi = N3.frac (22303365667) (549755813888) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G009082P04.l.lo = N3.frac (22363161789) (137438953472) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G009082P04.l.hi = N3.frac (178905294853) (1099511627776) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G009082P04.a.lo = N3.frac (268076927667) (1099511627776) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G009082P04.a.hi = N3.frac (268076927669) (1099511627776) := by simp only [q11EdgeS005G009082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G009082PE.getD 4 dflt).g.lo = q11EdgeS005G009082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G009082PE.getD 4 dflt).g.lo = N3.frac (44606731177) (1099511627776) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G009082PE.getD 4 dflt).g.hi = q11EdgeS005G009082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G009082PE.getD 4 dflt).g.hi = N3.frac (22303365667) (549755813888) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G009082PE.getD 4 dflt).l.lo = q11EdgeS005G009082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G009082PE.getD 4 dflt).l.lo = N3.frac (22363161789) (137438953472) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G009082PE.getD 4 dflt).l.hi = q11EdgeS005G009082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G009082PE.getD 4 dflt).l.hi = N3.frac (178905294853) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G009082PE.getD 4 dflt).a.lo = q11EdgeS005G009082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G009082PE.getD 4 dflt).a.lo = N3.frac (268076927667) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G009082PE.getD 4 dflt).a.hi = q11EdgeS005G009082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G009082PE.getD 4 dflt).a.hi = N3.frac (268076927669) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-43002065369025000 : Int) * (178905294853 : Int) * (4636013612464335064408260608 : Int) = (-961662148016674734766040625 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) = N3.frac (-961662148016674734766040625) (4636013612464335064408260608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-43002065369025000 : Int) * (22363161789 : Int) * (579501701558041883051032576 : Int) = (-120207768138582508023215625 : Int) * 33731438543067889 * 137438953472 := by decide +kernel
  have hBridge244 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) = N3.frac (-120207768138582508023215625) (579501701558041883051032576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-568249426362546581 : Int) * (268076927669 : Int) * (7417621779942936103053216972800 : Int) = (-152334560368943141565380249689 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi) = N3.frac (-152334560368943141565380249689) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-568249426362546581 : Int) * (268076927667 : Int) * (7417621779942936103053216972800 : Int) = (-152334560367806642712655156527 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo) = N3.frac (-152334560367806642712655156527) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-961662148016674734766040625 : Int) * 7417621779942936103053216972800 + (-152334560368943141565380249689 : Int) * 4636013612464335064408260608) * (7417621779942936103053216972800 : Int) = (-1690993997195622717191045249689 : Int) * 4636013612464335064408260608 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) = N3.frac (-1690993997195622717191045249689) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (579501701558041883051032576 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-120207768138582508023215625 : Int) * 7417621779942936103053216972800 + (-152334560367806642712655156527 : Int) * 579501701558041883051032576) * (7417621779942936103053216972800 : Int) = (-1690993992541662745409815156527 : Int) * 579501701558041883051032576 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) = N3.frac (-1690993992541662745409815156527) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G009082P05.g.lo = N3.frac (23768853361) (1099511627776) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G009082P05.g.hi = N3.frac (2971106671) (137438953472) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G009082P05.l.lo = N3.frac (312921580387) (2199023255552) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G009082P05.l.hi = N3.frac (312921580429) (2199023255552) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G009082P05.a.lo = N3.frac (4755592927) (34359738368) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G009082P05.a.hi = N3.frac (76089486833) (549755813888) := by simp only [q11EdgeS005G009082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G009082PE.getD 5 dflt).g.lo = q11EdgeS005G009082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G009082PE.getD 5 dflt).g.lo = N3.frac (23768853361) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G009082PE.getD 5 dflt).g.hi = q11EdgeS005G009082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G009082PE.getD 5 dflt).g.hi = N3.frac (2971106671) (137438953472) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G009082PE.getD 5 dflt).l.lo = q11EdgeS005G009082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G009082PE.getD 5 dflt).l.lo = N3.frac (312921580387) (2199023255552) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G009082PE.getD 5 dflt).l.hi = q11EdgeS005G009082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G009082PE.getD 5 dflt).l.hi = N3.frac (312921580429) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G009082PE.getD 5 dflt).a.lo = q11EdgeS005G009082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G009082PE.getD 5 dflt).a.lo = N3.frac (4755592927) (34359738368) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G009082PE.getD 5 dflt).a.hi = q11EdgeS005G009082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G009082PE.getD 5 dflt).a.hi = N3.frac (76089486833) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-43002065369025000 : Int) * (312921580429 : Int) * (9272027224928670128816521216 : Int) = (-1682034282123309012851465625 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) = N3.frac (-1682034282123309012851465625) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (713232863456051548370501632 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-43002065369025000 : Int) * (312921580387 : Int) * (713232863456051548370501632 : Int) = (-129387252453657551512621875 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge292 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) = N3.frac (-129387252453657551512621875) (713232863456051548370501632) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-568249426362546581 : Int) * (76089486833 : Int) * (3708810889971468051526608486400 : Int) = (-43237807245072791159348667973 : Int) * 6746287708613577800 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi) = N3.frac (-43237807245072791159348667973) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (231800680623216753220413030400 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-568249426362546581 : Int) * (4755592927 : Int) * (231800680623216753220413030400 : Int) = (-2702362952781533858311632587 : Int) * 6746287708613577800 * 34359738368 := by decide +kernel
  have hBridge302 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo) = N3.frac (-2702362952781533858311632587) (231800680623216753220413030400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-1682034282123309012851465625 : Int) * 3708810889971468051526608486400 + (-43237807245072791159348667973 : Int) * 9272027224928670128816521216) * (3708810889971468051526608486400 : Int) = (-716051520094396396299934917973 : Int) * 9272027224928670128816521216 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) = N3.frac (-716051520094396396299934917973) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (713232863456051548370501632 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (231800680623216753220413030400 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (115900340311608376610206515200 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-129387252453657551512621875 : Int) * 231800680623216753220413030400 + (-2702362952781533858311632587 : Int) * 713232863456051548370501632) * (115900340311608376610206515200 : Int) = (-22376610000110119049956870981 : Int) * 713232863456051548370501632 * 231800680623216753220413030400 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) = N3.frac (-22376610000110119049956870981) (115900340311608376610206515200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G009082P06.g.lo = N3.frac (310944689) (68719476736) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G009082P06.g.hi = N3.frac (1243778757) (274877906944) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G009082P06.l.lo = N3.frac (73192357549) (549755813888) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G009082P06.l.hi = N3.frac (292769430215) (2199023255552) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G009082P06.a.lo = N3.frac (16394168803) (549755813888) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G009082P06.a.hi = N3.frac (4098542201) (137438953472) := by simp only [q11EdgeS005G009082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G009082PE.getD 6 dflt).g.lo = q11EdgeS005G009082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G009082PE.getD 6 dflt).g.lo = N3.frac (310944689) (68719476736) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G009082PE.getD 6 dflt).g.hi = q11EdgeS005G009082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G009082PE.getD 6 dflt).g.hi = N3.frac (1243778757) (274877906944) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G009082PE.getD 6 dflt).l.lo = q11EdgeS005G009082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G009082PE.getD 6 dflt).l.lo = N3.frac (73192357549) (549755813888) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G009082PE.getD 6 dflt).l.hi = q11EdgeS005G009082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G009082PE.getD 6 dflt).l.hi = N3.frac (292769430215) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G009082PE.getD 6 dflt).a.lo = q11EdgeS005G009082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G009082PE.getD 6 dflt).a.lo = N3.frac (16394168803) (549755813888) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G009082PE.getD 6 dflt).a.hi = q11EdgeS005G009082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G009082PE.getD 6 dflt).a.hi = N3.frac (4098542201) (137438953472) := hBridge329.trans hBridge318
  have hInt331 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-43002065369025000 : Int) * (292769430215 : Int) * (9272027224928670128816521216 : Int) = (-1573711272019704120011296875 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) = N3.frac (-1573711272019704120011296875) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-43002065369025000 : Int) * (73192357549 : Int) * (2318006806232167532204130304 : Int) = (-393427817979393553689965625 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge340 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) = N3.frac (-393427817979393553689965625) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (71323286345605154837050163200 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-568249426362546581 : Int) * (4098542201 : Int) * (71323286345605154837050163200 : Int) = (-179153404203149160619751137 : Int) * 6746287708613577800 * 137438953472 := by decide +kernel
  have hBridge345 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi) = N3.frac (-179153404203149160619751137) (71323286345605154837050163200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-568249426362546581 : Int) * (16394168803 : Int) * (3708810889971468051526608486400 : Int) = (-9315977017995506925864512543 : Int) * 6746287708613577800 * 549755813888 := by decide +kernel
  have hBridge350 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo) = N3.frac (-9315977017995506925864512543) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (71323286345605154837050163200 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-1573711272019704120011296875 : Int) * 71323286345605154837050163200 + (-179153404203149160619751137 : Int) * 9272027224928670128816521216) * (927202722492867012881652121600 : Int) = (-159700121456611351089186452281 : Int) * 9272027224928670128816521216 * 71323286345605154837050163200 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) = N3.frac (-159700121456611351089186452281) (927202722492867012881652121600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-393427817979393553689965625 : Int) * 3708810889971468051526608486400 + (-9315977017995506925864512543 : Int) * 2318006806232167532204130304) * (3708810889971468051526608486400 : Int) = (-638800485785025192829809512543 : Int) * 2318006806232167532204130304 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) = N3.frac (-638800485785025192829809512543) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G009082P07.g.lo = N3.frac (-13372894297) (1099511627776) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G009082P07.g.hi = N3.frac (-13372894293) (1099511627776) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G009082P07.l.lo = N3.frac (74685673523) (549755813888) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G009082P07.l.hi = N3.frac (74685673529) (549755813888) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G009082P07.a.lo = N3.frac (-87377673403) (1099511627776) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G009082P07.a.hi = N3.frac (-87377673401) (1099511627776) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G009082PE.getD 7 dflt).g.lo = q11EdgeS005G009082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G009082PE.getD 7 dflt).g.lo = N3.frac (-13372894297) (1099511627776) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G009082PE.getD 7 dflt).g.hi = q11EdgeS005G009082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G009082PE.getD 7 dflt).g.hi = N3.frac (-13372894293) (1099511627776) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G009082PE.getD 7 dflt).l.lo = q11EdgeS005G009082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G009082PE.getD 7 dflt).l.lo = N3.frac (74685673523) (549755813888) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G009082PE.getD 7 dflt).l.hi = q11EdgeS005G009082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G009082PE.getD 7 dflt).l.hi = N3.frac (74685673529) (549755813888) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G009082PE.getD 7 dflt).a.lo = q11EdgeS005G009082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G009082PE.getD 7 dflt).a.lo = N3.frac (-87377673403) (1099511627776) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G009082PE.getD 7 dflt).a.hi = q11EdgeS005G009082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G009082PE.getD 7 dflt).a.hi = N3.frac (-87377673401) (1099511627776) := hBridge377.trans hBridge366
  have hInt379 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (62648832600869392762273792 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-43002065369025000 : Int) * (74685673529 : Int) * (62648832600869392762273792 : Int) = (-10850129105485533983240625 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge383 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) = N3.frac (-10850129105485533983240625) (62648832600869392762273792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-43002065369025000 : Int) * (74685673523 : Int) * (2318006806232167532204130304 : Int) = (-401454776870713208353134375 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge388 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) = N3.frac (-401454776870713208353134375) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-568249426362546581 : Int) * (-87377673401 : Int) * (7417621779942936103053216972800 : Int) = (49652312787012194573267191981 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge393 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi) = N3.frac (49652312787012194573267191981) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-568249426362546581 : Int) * (-87377673403 : Int) * (7417621779942936103053216972800 : Int) = (49652312788148693425992285143 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge398 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo) = N3.frac (49652312788148693425992285143) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (62648832600869392762273792 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-10850129105485533983240625 : Int) * 7417621779942936103053216972800 + (49652312787012194573267191981 : Int) * 62648832600869392762273792) * (7417621779942936103053216972800 : Int) = (-1235002973302475029042422808019 : Int) * 62648832600869392762273792 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) = N3.frac (-1235002973302475029042422808019) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-401454776870713208353134375 : Int) * 7417621779942936103053216972800 + (49652312788148693425992285143 : Int) * 2318006806232167532204130304) * (7417621779942936103053216972800 : Int) = (-1235002973198133573304037714857 : Int) * 2318006806232167532204130304 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) = N3.frac (-1235002973198133573304037714857) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G009082P08.g.lo = N3.frac (-16452261097) (549755813888) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G009082P08.g.hi = N3.frac (-32904521921) (1099511627776) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G009082P08.l.lo = N3.frac (165211879567) (1099511627776) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G009082P08.l.hi = N3.frac (82605940407) (549755813888) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G009082P08.a.lo = N3.frac (-51373904979) (274877906944) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G009082P08.a.hi = N3.frac (-102747809957) (549755813888) := by simp only [q11EdgeS005G009082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G009082PE.getD 8 dflt).g.lo = q11EdgeS005G009082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G009082PE.getD 8 dflt).g.lo = N3.frac (-16452261097) (549755813888) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G009082PE.getD 8 dflt).g.hi = q11EdgeS005G009082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G009082PE.getD 8 dflt).g.hi = N3.frac (-32904521921) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G009082PE.getD 8 dflt).l.lo = q11EdgeS005G009082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G009082PE.getD 8 dflt).l.lo = N3.frac (165211879567) (1099511627776) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G009082PE.getD 8 dflt).l.hi = q11EdgeS005G009082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G009082PE.getD 8 dflt).l.hi = N3.frac (82605940407) (549755813888) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G009082PE.getD 8 dflt).a.lo = q11EdgeS005G009082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G009082PE.getD 8 dflt).a.lo = N3.frac (-51373904979) (274877906944) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G009082PE.getD 8 dflt).a.hi = q11EdgeS005G009082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G009082PE.getD 8 dflt).a.hi = N3.frac (-102747809957) (549755813888) := hBridge425.trans hBridge414
  have hInt427 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-43002065369025000 : Int) * (82605940407 : Int) * (2318006806232167532204130304 : Int) = (-444028256156449701711646875 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge431 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) = N3.frac (-444028256156449701711646875) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-43002065369025000 : Int) * (165211879567 : Int) * (4636013612464335064408260608 : Int) = (-888056505609952464026521875 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge436 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) = N3.frac (-888056505609952464026521875) (4636013612464335064408260608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (285293145382420619348200652800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-568249426362546581 : Int) * (-102747809957 : Int) * (285293145382420619348200652800 : Int) = (4491260312928707837472931309 : Int) * 6746287708613577800 * 549755813888 := by decide +kernel
  have hBridge441 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi) = N3.frac (4491260312928707837472931309) (285293145382420619348200652800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-568249426362546581 : Int) * (-51373904979 : Int) * (1854405444985734025763304243200 : Int) = (29193192034320725656755326799 : Int) * 6746287708613577800 * 274877906944 := by decide +kernel
  have hBridge446 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo) = N3.frac (29193192034320725656755326799) (1854405444985734025763304243200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (285293145382420619348200652800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-444028256156449701711646875 : Int) * 285293145382420619348200652800 + (4491260312928707837472931309 : Int) * 2318006806232167532204130304) * (3708810889971468051526608486400 : Int) = (-652058825782246320851486892983 : Int) * 2318006806232167532204130304 * 285293145382420619348200652800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi)) = N3.frac (-652058825782246320851486892983) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-888056505609952464026521875 : Int) * 1854405444985734025763304243200 + (29193192034320725656755326799 : Int) * 4636013612464335064408260608) * (1854405444985734025763304243200 : Int) = (-326029410209660259953853423201 : Int) * 4636013612464335064408260608 * 1854405444985734025763304243200 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo)) = N3.frac (-326029410209660259953853423201) (1854405444985734025763304243200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G009082F00.g.lo = N3.frac (17989704201) (34359738368) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G009082F00.g.hi = N3.frac (575670534437) (1099511627776) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G009082F00.l.lo = N3.frac (712878830029) (1099511627776) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G009082F00.l.hi = N3.frac (356439415015) (549755813888) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G009082F00.a.lo = N3.frac (1023550103841) (1099511627776) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G009082F00.a.hi = N3.frac (1023550103843) (1099511627776) := by simp only [q11EdgeS005G009082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G009082FE.getD 0 dflt).g.lo = q11EdgeS005G009082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G009082FE.getD 0 dflt).g.lo = N3.frac (17989704201) (34359738368) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G009082FE.getD 0 dflt).g.hi = q11EdgeS005G009082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G009082FE.getD 0 dflt).g.hi = N3.frac (575670534437) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G009082FE.getD 0 dflt).l.lo = q11EdgeS005G009082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G009082FE.getD 0 dflt).l.lo = N3.frac (712878830029) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G009082FE.getD 0 dflt).l.hi = q11EdgeS005G009082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G009082FE.getD 0 dflt).l.hi = N3.frac (356439415015) (549755813888) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G009082FE.getD 0 dflt).a.lo = q11EdgeS005G009082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G009082FE.getD 0 dflt).a.lo = N3.frac (1023550103841) (1099511627776) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G009082FE.getD 0 dflt).a.hi = q11EdgeS005G009082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G009082FE.getD 0 dflt).a.hi = N3.frac (1023550103843) (1099511627776) := hBridge473.trans hBridge462
  have hInt475 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-43002065369025000 : Int) * (356439415015 : Int) * (2318006806232167532204130304 : Int) = (-1915953878071507637613796875 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge479 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) = N3.frac (-1915953878071507637613796875) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-43002065369025000 : Int) * (712878830029 : Int) * (4636013612464335064408260608 : Int) = (-3831907756137640017056465625 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge484 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) = N3.frac (-3831907756137640017056465625) (4636013612464335064408260608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-568249426362546581 : Int) * (1023550103843 : Int) * (7417621779942936103053216972800 : Int) = (-581631759362109734748474610783 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge489 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi) = N3.frac (-581631759362109734748474610783) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-568249426362546581 : Int) * (1023550103841 : Int) * (7417621779942936103053216972800 : Int) = (-581631759360973235895749517621 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge494 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo) = N3.frac (-581631759360973235895749517621) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-1915953878071507637613796875 : Int) * 7417621779942936103053216972800 + (-581631759362109734748474610783 : Int) * 2318006806232167532204130304) * (7417621779942936103053216972800 : Int) = (-6712684169190934175112624610783 : Int) * 2318006806232167532204130304 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) = N3.frac (-6712684169190934175112624610783) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-3831907756137640017056465625 : Int) * 7417621779942936103053216972800 + (-581631759360973235895749517621 : Int) * 4636013612464335064408260608) * (7417621779942936103053216972800 : Int) = (-6712684169181197263186094517621 : Int) * 4636013612464335064408260608 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) = N3.frac (-6712684169181197263186094517621) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G009082F01.g.lo = N3.frac (1502642237289) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G009082F01.g.hi = N3.frac (1502642237295) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G009082F01.l.lo = N3.frac (561991705203) (549755813888) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G009082F01.l.hi = N3.frac (1123983410407) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G009082F01.a.lo = N3.frac (1261609838533) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G009082F01.a.hi = N3.frac (1261609838535) (1099511627776) := by simp only [q11EdgeS005G009082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G009082FE.getD 1 dflt).g.lo = q11EdgeS005G009082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G009082FE.getD 1 dflt).g.lo = N3.frac (1502642237289) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G009082FE.getD 1 dflt).g.hi = q11EdgeS005G009082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G009082FE.getD 1 dflt).g.hi = N3.frac (1502642237295) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G009082FE.getD 1 dflt).l.lo = q11EdgeS005G009082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G009082FE.getD 1 dflt).l.lo = N3.frac (561991705203) (549755813888) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G009082FE.getD 1 dflt).l.hi = q11EdgeS005G009082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G009082FE.getD 1 dflt).l.hi = N3.frac (1123983410407) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G009082FE.getD 1 dflt).a.lo = q11EdgeS005G009082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G009082FE.getD 1 dflt).a.lo = N3.frac (1261609838533) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G009082FE.getD 1 dflt).a.hi = q11EdgeS005G009082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G009082FE.getD 1 dflt).a.hi = N3.frac (1261609838535) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (9638281938595291194195968 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-43002065369025000 : Int) * (1123983410407 : Int) * (9638281938595291194195968 : Int) = (-12560708962583541704896875 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) = N3.frac (-12560708962583541704896875) (9638281938595291194195968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-43002065369025000 : Int) * (561991705203 : Int) * (2318006806232167532204130304 : Int) = (-3020850505498654150942134375 : Int) * 33731438543067889 * 549755813888 := by decide +kernel
  have hBridge532 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) = N3.frac (-3020850505498654150942134375) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-568249426362546581 : Int) * (1261609838535 : Int) * (1483524355988587220610643394560 : Int) = (-143381813408171752885365259767 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi) = N3.frac (-143381813408171752885365259767) (1483524355988587220610643394560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-568249426362546581 : Int) * (1261609838533 : Int) * (7417621779942936103053216972800 : Int) = (-716909067039722265574101205673 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo) = N3.frac (-716909067039722265574101205673) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (9638281938595291194195968 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-12560708962583541704896875 : Int) * 1483524355988587220610643394560 + (-143381813408171752885365259767 : Int) * 9638281938595291194195968) * (1483524355988587220610643394560 : Int) = (-2076726136929030492103092259767 : Int) * 9638281938595291194195968 * 1483524355988587220610643394560 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) = N3.frac (-2076726136929030492103092259767) (1483524355988587220610643394560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-3020850505498654150942134375 : Int) * 7417621779942936103053216972800 + (-716909067039722265574101205673 : Int) * 2318006806232167532204130304) * (7417621779942936103053216972800 : Int) = (-10383630684635415548588931205673 : Int) * 2318006806232167532204130304 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) = N3.frac (-10383630684635415548588931205673) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G009082F02.g.lo = N3.frac (1396269213779) (549755813888) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G009082F02.g.hi = N3.frac (2792538427567) (1099511627776) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G009082F02.l.lo = N3.frac (1442668900085) (1099511627776) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G009082F02.l.hi = N3.frac (2885337800173) (2199023255552) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G009082F02.a.lo = N3.frac (345871478579) (274877906944) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G009082F02.a.hi = N3.frac (691742957159) (549755813888) := by simp only [q11EdgeS005G009082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G009082FE.getD 2 dflt).g.lo = q11EdgeS005G009082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G009082FE.getD 2 dflt).g.lo = N3.frac (1396269213779) (549755813888) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G009082FE.getD 2 dflt).g.hi = q11EdgeS005G009082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G009082FE.getD 2 dflt).g.hi = N3.frac (2792538427567) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G009082FE.getD 2 dflt).l.lo = q11EdgeS005G009082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G009082FE.getD 2 dflt).l.lo = N3.frac (1442668900085) (1099511627776) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G009082FE.getD 2 dflt).l.hi = q11EdgeS005G009082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G009082FE.getD 2 dflt).l.hi = N3.frac (2885337800173) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G009082FE.getD 2 dflt).a.lo = q11EdgeS005G009082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G009082FE.getD 2 dflt).a.lo = N3.frac (345871478579) (274877906944) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G009082FE.getD 2 dflt).a.hi = q11EdgeS005G009082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G009082FE.getD 2 dflt).a.hi = N3.frac (691742957159) (549755813888) := hBridge569.trans hBridge558
  have hInt571 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-43002065369025000 : Int) * (2885337800173 : Int) * (9272027224928670128816521216 : Int) = (-15509435586844767369230165625 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) = N3.frac (-15509435586844767369230165625) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-43002065369025000 : Int) * (1442668900085 : Int) * (4636013612464335064408260608 : Int) = (-7754717793414320797358390625 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge580 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) = N3.frac (-7754717793414320797358390625) (4636013612464335064408260608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-568249426362546581 : Int) * (691742957159 : Int) * (3708810889971468051526608486400 : Int) = (-393082538595933384782824923379 : Int) * 6746287708613577800 * 549755813888 := by decide +kernel
  have hBridge585 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi) = N3.frac (-393082538595933384782824923379) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-568249426362546581 : Int) * (345871478579 : Int) * (1854405444985734025763304243200 : Int) = (-196541269297682567678231188399 : Int) * 6746287708613577800 * 274877906944 := by decide +kernel
  have hBridge590 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo) = N3.frac (-196541269297682567678231188399) (1854405444985734025763304243200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-15509435586844767369230165625 : Int) * 3708810889971468051526608486400 + (-393082538595933384782824923379 : Int) * 9272027224928670128816521216) * (3708810889971468051526608486400 : Int) = (-6596856773333840332474891173379 : Int) * 9272027224928670128816521216 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) = N3.frac (-6596856773333840332474891173379) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-7754717793414320797358390625 : Int) * 1854405444985734025763304243200 + (-196541269297682567678231188399 : Int) * 4636013612464335064408260608) * (1854405444985734025763304243200 : Int) = (-3298428386663410886621587438399 : Int) * 4636013612464335064408260608 * 1854405444985734025763304243200 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) = N3.frac (-3298428386663410886621587438399) (1854405444985734025763304243200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G009082F03.g.lo = N3.frac (2183128705957) (549755813888) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G009082F03.g.hi = N3.frac (4366257415771) (1099511627776) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G009082F03.l.lo = N3.frac (3391700961947) (2199023255552) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G009082F03.l.hi = N3.frac (3391700963647) (2199023255552) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G009082F03.a.lo = N3.frac (1455839707647) (1099511627776) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G009082F03.a.hi = N3.frac (1455839707649) (1099511627776) := by simp only [q11EdgeS005G009082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G009082FE.getD 3 dflt).g.lo = q11EdgeS005G009082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G009082FE.getD 3 dflt).g.lo = N3.frac (2183128705957) (549755813888) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G009082FE.getD 3 dflt).g.hi = q11EdgeS005G009082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G009082FE.getD 3 dflt).g.hi = N3.frac (4366257415771) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G009082FE.getD 3 dflt).l.lo = q11EdgeS005G009082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G009082FE.getD 3 dflt).l.lo = N3.frac (3391700961947) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G009082FE.getD 3 dflt).l.hi = q11EdgeS005G009082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G009082FE.getD 3 dflt).l.hi = N3.frac (3391700963647) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G009082FE.getD 3 dflt).a.lo = q11EdgeS005G009082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G009082FE.getD 3 dflt).a.lo = N3.frac (1455839707647) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G009082FE.getD 3 dflt).a.hi = q11EdgeS005G009082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G009082FE.getD 3 dflt).a.hi = N3.frac (1455839707649) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-43002065369025000 : Int) * (3391700963647 : Int) * (9272027224928670128816521216 : Int) = (-18231268318866672395604271875 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) = N3.frac (-18231268318866672395604271875) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-43002065369025000 : Int) * (3391700961947 : Int) * (9272027224928670128816521216 : Int) = (-18231268309728733504686459375 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) = N3.frac (-18231268309728733504686459375) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-568249426362546581 : Int) * (1455839707649 : Int) * (7417621779942936103053216972800 : Int) = (-827280078747361767966184498069 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi) = N3.frac (-827280078747361767966184498069) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (570586290764841238696401305600 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-568249426362546581 : Int) * (1455839707647 : Int) * (570586290764841238696401305600 : Int) = (-63636929134325020701035338839 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo) = N3.frac (-63636929134325020701035338839) (570586290764841238696401305600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-18231268318866672395604271875 : Int) * 7417621779942936103053216972800 + (-827280078747361767966184498069 : Int) * 9272027224928670128816521216) * (7417621779942936103053216972800 : Int) = (-15412294733840699684449601998069 : Int) * 9272027224928670128816521216 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)) = N3.frac (-15412294733840699684449601998069) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (570586290764841238696401305600 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (83344064943179057337676595200 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-18231268309728733504686459375 : Int) * 570586290764841238696401305600 + (-63636929134325020701035338839 : Int) * 9272027224928670128816521216) * (83344064943179057337676595200 : Int) = (-173171850859878787335535133763 : Int) * 9272027224928670128816521216 * 570586290764841238696401305600 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)) = N3.frac (-173171850859878787335535133763) (83344064943179057337676595200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G009082F04.g.lo = N3.frac (6169347317621) (1099511627776) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G009082F04.g.hi = N3.frac (3084673658815) (549755813888) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G009082F04.l.lo = N3.frac (476025178253) (274877906944) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G009082F04.l.hi = N3.frac (1904100713013) (1099511627776) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G009082F04.a.lo = N3.frac (375843932745) (274877906944) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G009082F04.a.hi = N3.frac (751687865491) (549755813888) := by simp only [q11EdgeS005G009082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G009082FE.getD 4 dflt).g.lo = q11EdgeS005G009082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G009082FE.getD 4 dflt).g.lo = N3.frac (6169347317621) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G009082FE.getD 4 dflt).g.hi = q11EdgeS005G009082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G009082FE.getD 4 dflt).g.hi = N3.frac (3084673658815) (549755813888) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G009082FE.getD 4 dflt).l.lo = q11EdgeS005G009082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G009082FE.getD 4 dflt).l.lo = N3.frac (476025178253) (274877906944) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G009082FE.getD 4 dflt).l.hi = q11EdgeS005G009082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G009082FE.getD 4 dflt).l.hi = N3.frac (1904100713013) (1099511627776) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G009082FE.getD 4 dflt).a.lo = q11EdgeS005G009082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G009082FE.getD 4 dflt).a.lo = N3.frac (375843932745) (274877906944) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G009082FE.getD 4 dflt).a.hi = q11EdgeS005G009082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G009082FE.getD 4 dflt).a.hi = N3.frac (751687865491) (549755813888) := hBridge665.trans hBridge654
  have hInt667 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-43002065369025000 : Int) * (1904100713013 : Int) * (4636013612464335064408260608 : Int) = (-10235032916274017183077790625 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge671 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.hi) = N3.frac (-10235032916274017183077790625) (4636013612464335064408260608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-43002065369025000 : Int) * (476025178253 : Int) * (1159003403116083766102065152 : Int) = (-2558758229067160481226665625 : Int) * 33731438543067889 * 274877906944 := by decide +kernel
  have hBridge676 : (q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.lo) = N3.frac (-2558758229067160481226665625) (1159003403116083766102065152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-568249426362546581 : Int) * (751687865491 : Int) * (3708810889971468051526608486400 : Int) = (-427146198368947823778949936271 : Int) * 6746287708613577800 * 549755813888 := by decide +kernel
  have hBridge681 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.hi) = N3.frac (-427146198368947823778949936271) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (370881088997146805152660848640 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-568249426362546581 : Int) * (375843932745 : Int) * (370881088997146805152660848640 : Int) = (-42714619836837957435258738969 : Int) * 6746287708613577800 * 274877906944 := by decide +kernel
  have hBridge686 : (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.lo) = N3.frac (-42714619836837957435258738969) (370881088997146805152660848640) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (4636013612464335064408260608 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-10235032916274017183077790625 : Int) * 3708810889971468051526608486400 + (-427146198368947823778949936271 : Int) * 4636013612464335064408260608) * (3708810889971468051526608486400 : Int) = (-8615172531388161570241182436271 : Int) * 4636013612464335064408260608 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.hi)) = N3.frac (-8615172531388161570241182436271) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (1159003403116083766102065152 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (370881088997146805152660848640 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (370881088997146805152660848640 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-2558758229067160481226665625 : Int) * 370881088997146805152660848640 + (-42714619836837957435258738969 : Int) * 1159003403116083766102065152) * (370881088997146805152660848640 : Int) = (-861517253138329311427791738969 : Int) * 1159003403116083766102065152 * 370881088997146805152660848640 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.lo)) = N3.frac (-861517253138329311427791738969) (370881088997146805152660848640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G009082E0.g.lo = N3.frac (69566229205) (274877906944) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G009082E0.g.hi = N3.frac (34783114603) (137438953472) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G009082E0.l.lo = N3.frac (950248130965) (2199023255552) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G009082E0.l.hi = N3.frac (475124065483) (1099511627776) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G009082E0.a.lo = N3.frac (404554949447) (549755813888) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G009082E0.a.hi = N3.frac (50569368681) (68719476736) := by simp only [q11EdgeS005G009082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (125297665201738785524547584 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-43002065369025000 : Int) * (475124065483 : Int) * (125297665201738785524547584 : Int) = (-69024716629381353580621875 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge707 : (q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) = N3.frac (-69024716629381353580621875) (125297665201738785524547584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-43002065369025000 : Int) * (950248130965 : Int) * (9272027224928670128816521216 : Int) = (-5107829030568844906794890625 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) = N3.frac (-5107829030568844906794890625) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (35661643172802577418525081600 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-568249426362546581 : Int) * (50569368681 : Int) * (35661643172802577418525081600 : Int) = (-2210462672653413755740386897 : Int) * 6746287708613577800 * 68719476736 := by decide +kernel
  have hBridge717 : (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi) = N3.frac (-2210462672653413755740386897) (35661643172802577418525081600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-568249426362546581 : Int) * (404554949447 : Int) * (3708810889971468051526608486400 : Int) = (-229888117955386781170637690707 : Int) * 6746287708613577800 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo) = N3.frac (-229888117955386781170637690707) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (125297665201738785524547584 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (35661643172802577418525081600 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (463601361246433506440826060800 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-69024716629381353580621875 : Int) * 35661643172802577418525081600 + (-2210462672653413755740386897 : Int) * 125297665201738785524547584) * (463601361246433506440826060800 : Int) = (-284127466273205387072925967161 : Int) * 125297665201738785524547584 * 35661643172802577418525081600 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)) = N3.frac (-284127466273205387072925967161) (463601361246433506440826060800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-5107829030568844906794890625 : Int) * 3708810889971468051526608486400 + (-229888117955386781170637690707 : Int) * 9272027224928670128816521216) * (3708810889971468051526608486400 : Int) = (-2273019730182924743888593940707 : Int) * 9272027224928670128816521216 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)) = N3.frac (-2273019730182924743888593940707) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G009082E2.g.lo = N3.frac (-247006012179) (1099511627776) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G009082E2.g.hi = N3.frac (-123503006087) (549755813888) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G009082E2.l.lo = N3.frac (885239076637) (2199023255552) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G009082E2.l.hi = N3.frac (885239076639) (2199023255552) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G009082E2.a.lo = N3.frac (-771980595325) (1099511627776) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G009082E2.a.hi = N3.frac (-771980595323) (1099511627776) := by simp only [q11EdgeS005G009082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-43002065369025000 : Int) * (885239076639 : Int) * (9272027224928670128816521216 : Int) = (-4758388580105701223963371875 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) = N3.frac (-4758388580105701223963371875) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-43002065369025000 : Int) * (885239076637 : Int) * (9272027224928670128816521216 : Int) = (-4758388580094950707621115625 : Int) * 33731438543067889 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) = N3.frac (-4758388580094950707621115625) (9272027224928670128816521216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-568249426362546581 : Int) * (-771980595323 : Int) * (7417621779942936103053216972800 : Int) = (438677530455311960030698240663 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi) = N3.frac (438677530455311960030698240663) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (296704871197717444122128678912 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-568249426362546581 : Int) * (-771980595325 : Int) * (296704871197717444122128678912 : Int) = (17547101218257938355336933353 : Int) * 6746287708613577800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo) = N3.frac (17547101218257938355336933353) (296704871197717444122128678912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-4758388580105701223963371875 : Int) * 7417621779942936103053216972800 + (438677530455311960030698240663 : Int) * 9272027224928670128816521216) * (7417621779942936103053216972800 : Int) = (-3368033333629249019139999259337 : Int) * 9272027224928670128816521216 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi)) = N3.frac (-3368033333629249019139999259337) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (9272027224928670128816521216 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (296704871197717444122128678912 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (296704871197717444122128678912 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-4758388580094950707621115625 : Int) * 296704871197717444122128678912 + (17547101218257938355336933353 : Int) * 9272027224928670128816521216) * (296704871197717444122128678912 : Int) = (-134721333344780484288538766647 : Int) * 9272027224928670128816521216 * 296704871197717444122128678912 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo)) = N3.frac (-134721333344780484288538766647) (296704871197717444122128678912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (74176217799429361030532169728 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-34569728521817042711766257639 : Int) * 3708810889971468051526608486400 - (-1470627536887037350024775783271 : Int) * 74176217799429361030532169728) * (3708810889971468051526608486400 : Int) = (-257858889203814785563537098679 : Int) * 74176217799429361030532169728 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))) = N3.frac (-257858889203814785563537098679) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (71323286345605154837050163200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-1728486426085983679625047835369 : Int) * 71323286345605154837050163200 - (-28281298786424152101086386151 : Int) * 3708810889971468051526608486400) * (3708810889971468051526608486400 : Int) = (-257858889191927770368555755517 : Int) * 3708810889971468051526608486400 * 71323286345605154837050163200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))) = N3.frac (-257858889191927770368555755517) (3708810889971468051526608486400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (347701020934825129830619545600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-257858889203814785563537098679 : Int) * (347701020934825129830619545600000000000000 : Int) = (-1805012224426703498944759690753 : Int) * 93750000000 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)))) = N3.frac (-1805012224426703498944759690753) (347701020934825129830619545600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (115900340311608376610206515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-257858889191927770368555755517 : Int) * (115900340311608376610206515200000000000000 : Int) = (-601670741447831464193296762873 : Int) * 93750000000 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)))) = N3.frac (-601670741447831464193296762873) (115900340311608376610206515200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (347701020934825129830619545600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (347701020934825129830619545600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 347701020934825129830619545600000000000000 + (-1805012224426703498944759690753 : Int) * 1) * (347701020934825129830619545600000000000000 : Int) = (-1805012224426703498944759690753 : Int) * 1 * 347701020934825129830619545600000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) = N3.frac (-1805012224426703498944759690753) (347701020934825129830619545600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (115900340311608376610206515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (115900340311608376610206515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 115900340311608376610206515200000000000000 + (-601670741447831464193296762873 : Int) * 1) * (115900340311608376610206515200000000000000 : Int) = (-601670741447831464193296762873 : Int) * 1 * 115900340311608376610206515200000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) = N3.frac (-601670741447831464193296762873) (115900340311608376610206515200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (71323286345605154837050163200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-28281298786424152101086386151 : Int) * 7417621779942936103053216972800 - (-2463405057597369622801697981267 : Int) * 71323286345605154837050163200) * (7417621779942936103053216972800 : Int) = (-477850016190742195711286178437 : Int) * 71323286345605154837050163200 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))) = N3.frac (-477850016190742195711286178437) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-1470627536887037350024775783271 : Int) * 7417621779942936103053216972800 - (-2463405057620007154338935574429 : Int) * 3708810889971468051526608486400) * (7417621779942936103053216972800 : Int) = (-477850016154067545710615992113 : Int) * 3708810889971468051526608486400 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))) = N3.frac (-477850016154067545710615992113) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-477850016190742195711286178437 : Int) * (1 : Int) = (0 : Int) * 1 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-477850016154067545710615992113 : Int) * (1 : Int) = (0 : Int) * 1 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (347701020934825129830619545600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (347701020934825129830619545600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-1805012224426703498944759690753 : Int) * 1 + (0 : Int) * 347701020934825129830619545600000000000000) * (347701020934825129830619545600000000000000 : Int) = (-1805012224426703498944759690753 : Int) * 347701020934825129830619545600000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) = N3.frac (-1805012224426703498944759690753) (347701020934825129830619545600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (115900340311608376610206515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (115900340311608376610206515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-601670741447831464193296762873 : Int) * 1 + (0 : Int) * 115900340311608376610206515200000000000000) * (115900340311608376610206515200000000000000 : Int) = (-601670741447831464193296762873 : Int) * 115900340311608376610206515200000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) = N3.frac (-601670741447831464193296762873) (115900340311608376610206515200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-2463405057620007154338935574429 : Int) * 1483524355988587220610643394560 - (-408110015376137209663241166917 : Int) * 7417621779942936103053216972800) * (1854405444985734025763304243200 : Int) = (-105713745184830276505682434961 : Int) * 7417621779942936103053216972800 * 1483524355988587220610643394560 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))) = N3.frac (-105713745184830276505682434961) (1854405444985734025763304243200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (92720272249286701288165212160 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-2463405057597369622801697981267 : Int) * 7417621779942936103053216972800 - (-2040550077354845266228205927747 : Int) * 7417621779942936103053216972800) * (92720272249286701288165212160 : Int) = (-5285687253031554457168650669 : Int) * 7417621779942936103053216972800 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))) = N3.frac (-5285687253031554457168650669) (92720272249286701288165212160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (27816081674786010386449563648000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-105713745184830276505682434961 : Int) * (27816081674786010386449563648000000000000 : Int) = (-455426046658815954957849488087749911133 : Int) * 15000000000 * 1854405444985734025763304243200 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)))) = N3.frac (-455426046658815954957849488087749911133) (27816081674786010386449563648000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (92720272249286701288165212160 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (463601361246433506440826060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-5285687253031554457168650669 : Int) * (463601361246433506440826060800000000000 : Int) = (-7590434102062544321079428207563844419 : Int) * 15000000000 * 92720272249286701288165212160 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)))) = N3.frac (-7590434102062544321079428207563844419) (463601361246433506440826060800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (347701020934825129830619545600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (27816081674786010386449563648000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (231800680623216753220413030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-1805012224426703498944759690753 : Int) * 27816081674786010386449563648000000000000 + (-455426046658815954957849488087749911133 : Int) * 347701020934825129830619545600000000000000) * (231800680623216753220413030400000000000000 : Int) = (-3795217056693474440933214733361089053277 : Int) * 347701020934825129830619545600000000000000 * 27816081674786010386449563648000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) = N3.frac (-3795217056693474440933214733361089053277) (231800680623216753220413030400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (115900340311608376610206515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (463601361246433506440826060800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (115900340311608376610206515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-601670741447831464193296762873 : Int) * 463601361246433506440826060800000000000 + (-7590434102062544321079428207563844419 : Int) * 115900340311608376610206515200000000000000) * (115900340311608376610206515200000000000000 : Int) = (-1897608526117306821717688516084257867623 : Int) * 115900340311608376610206515200000000000000 * 463601361246433506440826060800000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) = N3.frac (-1897608526117306821717688516084257867623) (115900340311608376610206515200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (370881088997146805152660848640 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-2040550077354845266228205927747 : Int) * 7417621779942936103053216972800 - (-1690993992541662745409815156527 : Int) * 7417621779942936103053216972800) * (370881088997146805152660848640 : Int) = (-17477804240659126040919538561 : Int) * 7417621779942936103053216972800 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))) = N3.frac (-17477804240659126040919538561) (370881088997146805152660848640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (115900340311608376610206515200 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-408110015376137209663241166917 : Int) * 7417621779942936103053216972800 - (-1690993997195622717191045249689 : Int) * 1483524355988587220610643394560) * (115900340311608376610206515200 : Int) = (-5461813745079114548830634139 : Int) * 1483524355988587220610643394560 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))) = N3.frac (-5461813745079114548830634139) (115900340311608376610206515200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (370881088997146805152660848640 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (139080408373930051932247818240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-17477804240659126040919538561 : Int) * (139080408373930051932247818240000000000000 : Int) = (-3616841683029285575413415549139382072769 : Int) * 375000000000 * 370881088997146805152660848640 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)))) = N3.frac (-3616841683029285575413415549139382072769) (139080408373930051932247818240000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (115900340311608376610206515200 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (14487542538951047076275814400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-5461813745079114548830634139 : Int) * (14487542538951047076275814400000000000000 : Int) = (-376754336455089399122887912575633695177 : Int) * 375000000000 * 115900340311608376610206515200 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)))) = N3.frac (-376754336455089399122887912575633695177) (14487542538951047076275814400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (231800680623216753220413030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (139080408373930051932247818240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (173850510467412564915309772800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-3795217056693474440933214733361089053277 : Int) * 139080408373930051932247818240000000000000 + (-3616841683029285575413415549139382072769 : Int) * 231800680623216753220413030400000000000000) * (173850510467412564915309772800000000000000 : Int) = (-7367464896306712799966680486445044380919 : Int) * 231800680623216753220413030400000000000000 * 139080408373930051932247818240000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) = N3.frac (-7367464896306712799966680486445044380919) (173850510467412564915309772800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (115900340311608376610206515200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (14487542538951047076275814400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (1302251014737172770901196800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-1897608526117306821717688516084257867623 : Int) * 14487542538951047076275814400000000000000 + (-376754336455089399122887912575633695177 : Int) * 115900340311608376610206515200000000000000) * (1302251014737172770901196800000000000000 : Int) = (-55187002446719348479784177715610420551 : Int) * 115900340311608376610206515200000000000000 * 14487542538951047076275814400000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) = N3.frac (-55187002446719348479784177715610420551) (1302251014737172770901196800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (115900340311608376610206515200 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-1690993997195622717191045249689 : Int) * 115900340311608376610206515200 - (-22376610000110119049956870981 : Int) * 7417621779942936103053216972800) * (1483524355988587220610643394560 : Int) = (-51778191437715019598761101381 : Int) * 7417621779942936103053216972800 * 115900340311608376610206515200 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))) = N3.frac (-51778191437715019598761101381) (1483524355988587220610643394560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-1690993992541662745409815156527 : Int) * 3708810889971468051526608486400 - (-716051520094396396299934917973 : Int) * 7417621779942936103053216972800) * (7417621779942936103053216972800 : Int) = (-258890952352869952809945320581 : Int) * 7417621779942936103053216972800 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))) = N3.frac (-258890952352869952809945320581) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (3708810889971468051526608486400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-51778191437715019598761101381 : Int) * (3708810889971468051526608486400000000000 : Int) = (-90043721886264940320278255746377826299 : Int) * 7500000000 * 1483524355988587220610643394560 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)))) = N3.frac (-90043721886264940320278255746377826299) (3708810889971468051526608486400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (55632163349572020772899127296000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-258890952352869952809945320581 : Int) * (55632163349572020772899127296000000000000 : Int) = (-1350655803065694951367718464856918549297 : Int) * 7500000000 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)))) = N3.frac (-1350655803065694951367718464856918549297) (55632163349572020772899127296000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (173850510467412564915309772800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (3708810889971468051526608486400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (1390804083739300519322478182400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-7367464896306712799966680486445044380919 : Int) * 3708810889971468051526608486400000000000 + (-90043721886264940320278255746377826299 : Int) * 173850510467412564915309772800000000000000) * (1390804083739300519322478182400000000000000 : Int) = (-92706114877803055019837789796452039909477 : Int) * 173850510467412564915309772800000000000000 * 3708810889971468051526608486400000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) = N3.frac (-92706114877803055019837789796452039909477) (1390804083739300519322478182400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (1302251014737172770901196800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (55632163349572020772899127296000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (1390804083739300519322478182400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-55187002446719348479784177715610420551 : Int) * 55632163349572020772899127296000000000000 + (-1350655803065694951367718464856918549297 : Int) * 1302251014737172770901196800000000000000) * (1390804083739300519322478182400000000000000 : Int) = (-92706113689738637960602463421694892880893 : Int) * 1302251014737172770901196800000000000000 * 55632163349572020772899127296000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) = N3.frac (-92706113689738637960602463421694892880893) (1390804083739300519322478182400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (28529314538242061934820065280 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-716051520094396396299934917973 : Int) * 3708810889971468051526608486400 - (-638800485785025192829809512543 : Int) * 3708810889971468051526608486400) * (28529314538242061934820065280 : Int) = (-594238725456701565154810811 : Int) * 3708810889971468051526608486400 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))) = N3.frac (-594238725456701565154810811) (28529314538242061934820065280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (115900340311608376610206515200 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-22376610000110119049956870981 : Int) * 927202722492867012881652121600 - (-159700121456611351089186452281 : Int) * 115900340311608376610206515200) * (927202722492867012881652121600 : Int) = (-19312758544269601310468515567 : Int) * 115900340311608376610206515200 * 927202722492867012881652121600 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))) = N3.frac (-19312758544269601310468515567) (927202722492867012881652121600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (28529314538242061934820065280 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (2674623237960193306389381120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-594238725456701565154810811 : Int) * (2674623237960193306389381120000000000000 : Int) = (-47785529745762508025664661175337051641 : Int) * 93750000000 * 28529314538242061934820065280 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)))) = N3.frac (-47785529745762508025664661175337051641) (2674623237960193306389381120000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (86925255233706282457654886400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-19312758544269601310468515567 : Int) * (86925255233706282457654886400000000000000 : Int) = (-1553029714077710039777692145092932233077 : Int) * 93750000000 * 927202722492867012881652121600 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)))) = N3.frac (-1553029714077710039777692145092932233077) (86925255233706282457654886400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (1390804083739300519322478182400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (2674623237960193306389381120000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (1390804083739300519322478182400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-92706114877803055019837789796452039909477 : Int) * 2674623237960193306389381120000000000000 + (-47785529745762508025664661175337051641 : Int) * 1390804083739300519322478182400000000000000) * (1390804083739300519322478182400000000000000 : Int) = (-117554590345599559193183413607627306762797 : Int) * 1390804083739300519322478182400000000000000 * 2674623237960193306389381120000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))))) = N3.frac (-117554590345599559193183413607627306762797) (1390804083739300519322478182400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (1390804083739300519322478182400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (86925255233706282457654886400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (3708810889971468051526608486400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-92706113689738637960602463421694892880893 : Int) * 86925255233706282457654886400000000000000 + (-1553029714077710039777692145092932233077 : Int) * 1390804083739300519322478182400000000000000) * (3708810889971468051526608486400000000000 : Int) = (-313478904306618662925454767315151489627 : Int) * 1390804083739300519322478182400000000000000 * 86925255233706282457654886400000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))))) = N3.frac (-313478904306618662925454767315151489627) (3708810889971468051526608486400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-159700121456611351089186452281 : Int) * 7417621779942936103053216972800 - (-1235002973198133573304037714857 : Int) * 927202722492867012881652121600) * (7417621779942936103053216972800 : Int) = (-42597998454757235409453903391 : Int) * 927202722492867012881652121600 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo))) = N3.frac (-42597998454757235409453903391) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-638800485785025192829809512543 : Int) * 7417621779942936103053216972800 - (-1235002973302475029042422808019 : Int) * 3708810889971468051526608486400) * (7417621779942936103053216972800 : Int) = (-42597998267575356617196217067 : Int) * 3708810889971468051526608486400 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi))) = N3.frac (-42597998267575356617196217067) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (695402041869650259661239091200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-42597998454757235409453903391 : Int) * (695402041869650259661239091200000000000000 : Int) = (-3993562355090892821181546207496796096609 : Int) * 93750000000 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)))) = N3.frac (-3993562355090892821181546207496796096609) (695402041869650259661239091200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (695402041869650259661239091200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-42597998267575356617196217067 : Int) * (695402041869650259661239091200000000000000 : Int) = (-3993562337542591684594569993414053782933 : Int) * 93750000000 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)))) = N3.frac (-3993562337542591684594569993414053782933) (695402041869650259661239091200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (1390804083739300519322478182400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (695402041869650259661239091200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (278160816747860103864495636480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-117554590345599559193183413607627306762797 : Int) * 695402041869650259661239091200000000000000 + (-3993562355090892821181546207496796096609 : Int) * 1390804083739300519322478182400000000000000) * (278160816747860103864495636480000000000000 : Int) = (-25108343011156268967109301204524179791203 : Int) * 1390804083739300519322478182400000000000000 * 695402041869650259661239091200000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo))))) = N3.frac (-25108343011156268967109301204524179791203) (278160816747860103864495636480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (3708810889971468051526608486400000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (695402041869650259661239091200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (106984929518407732255575244800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-313478904306618662925454767315151489627 : Int) * 695402041869650259661239091200000000000000 + (-3993562337542591684594569993414053782933 : Int) * 3708810889971468051526608486400000000000) * (106984929518407732255575244800000000000000 : Int) = (-9657054906928244766633436748462301244307 : Int) * 3708810889971468051526608486400000000000 * 695402041869650259661239091200000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi))))) = N3.frac (-9657054906928244766633436748462301244307) (106984929518407732255575244800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-1235002973302475029042422808019 : Int) * 1854405444985734025763304243200 - (-326029410209660259953853423201 : Int) * 7417621779942936103053216972800) * (1483524355988587220610643394560 : Int) = (13822933507233202154598176957 : Int) * 7417621779942936103053216972800 * 1854405444985734025763304243200 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))) = N3.frac (13822933507233202154598176957) (1483524355988587220610643394560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-1235002973198133573304037714857 : Int) * 3708810889971468051526608486400 - (-652058825782246320851486892983 : Int) * 7417621779942936103053216972800) * (7417621779942936103053216972800 : Int) = (69114678366359068398936071109 : Int) * 7417621779942936103053216972800 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))) = N3.frac (69114678366359068398936071109) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (139080408373930051932247818240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (13822933507233202154598176957 : Int) * (139080408373930051932247818240000000000000 : Int) = (1295900016289289768486345887564151823043 : Int) * 93750000000 * 1483524355988587220610643394560 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo)))) = N3.frac (1295900016289289768486345887564151823043) (139080408373930051932247818240000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (231800680623216753220413030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (69114678366359068398936071109 : Int) * (231800680623216753220413030400000000000000 : Int) = (2159833698925682661344632532689937976297 : Int) * 93750000000 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi)))) = N3.frac (2159833698925682661344632532689937976297) (231800680623216753220413030400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (278160816747860103864495636480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (139080408373930051932247818240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (278160816747860103864495636480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-25108343011156268967109301204524179791203 : Int) * 139080408373930051932247818240000000000000 + (1295900016289289768486345887564151823043 : Int) * 278160816747860103864495636480000000000000) * (278160816747860103864495636480000000000000 : Int) = (-22516542978577689430136609429395876145117 : Int) * 278160816747860103864495636480000000000000 * 139080408373930051932247818240000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))))) = N3.frac (-22516542978577689430136609429395876145117) (278160816747860103864495636480000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (106984929518407732255575244800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (231800680623216753220413030400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (1390804083739300519322478182400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-9657054906928244766633436748462301244307 : Int) * 231800680623216753220413030400000000000000 + (2159833698925682661344632532689937976297 : Int) * 106984929518407732255575244800000000000000) * (1390804083739300519322478182400000000000000 : Int) = (-112582711596513085998166882533870288318209 : Int) * 106984929518407732255575244800000000000000 * 231800680623216753220413030400000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))))) = N3.frac (-112582711596513085998166882533870288318209) (1390804083739300519322478182400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (100238132161391028419638067200 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-2076726136929030492103092259767 : Int) * 7417621779942936103053216972800 - (-6712684169181197263186094517621 : Int) * 1483524355988587220610643394560) * (100238132161391028419638067200 : Int) = (-49607385344107502666613064611 : Int) * 1483524355988587220610643394560 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo))) = N3.frac (-49607385344107502666613064611) (100238132161391028419638067200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (20047626432278205683927613440 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-10383630684635415548588931205673 : Int) * 7417621779942936103053216972800 - (-6712684169190934175112624610783 : Int) * 7417621779942936103053216972800) * (20047626432278205683927613440 : Int) = (-9921477068768868576962990797 : Int) * 7417621779942936103053216972800 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi))) = N3.frac (-9921477068768868576962990797) (20047626432278205683927613440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (100238132161391028419638067200 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (6264883260086939276227379200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-49607385344107502666613064611 : Int) * (6264883260086939276227379200000000000000 : Int) = (-2412723657482257196274084526482126215767 : Int) * 187500000000 * 100238132161391028419638067200 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)))) = N3.frac (-2412723657482257196274084526482126215767) (6264883260086939276227379200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (20047626432278205683927613440 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (3758929956052163565736427520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-9921477068768868576962990797 : Int) * (3758929956052163565736427520000000000000 : Int) = (-1447634194481674834233868843395910300427 : Int) * 187500000000 * 20047626432278205683927613440 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)))) = N3.frac (-1447634194481674834233868843395910300427) (3758929956052163565736427520000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (6264883260086939276227379200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (6264883260086939276227379200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 6264883260086939276227379200000000000000 + (-2412723657482257196274084526482126215767 : Int) * 1) * (6264883260086939276227379200000000000000 : Int) = (-2412723657482257196274084526482126215767 : Int) * 1 * 6264883260086939276227379200000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo))))) = N3.frac (-2412723657482257196274084526482126215767) (6264883260086939276227379200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (3758929956052163565736427520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (3758929956052163565736427520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 3758929956052163565736427520000000000000 + (-1447634194481674834233868843395910300427 : Int) * 1) * (3758929956052163565736427520000000000000 : Int) = (-1447634194481674834233868843395910300427 : Int) * 1 * 3758929956052163565736427520000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi))))) = N3.frac (-1447634194481674834233868843395910300427) (3758929956052163565736427520000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-6596856773333840332474891173379 : Int) * 7417621779942936103053216972800 - (-10383630684635415548588931205673 : Int) * 3708810889971468051526608486400) * (1483524355988587220610643394560 : Int) = (-562016572406453023272170228217 : Int) * 3708810889971468051526608486400 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo))) = N3.frac (-562016572406453023272170228217) (1483524355988587220610643394560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-3298428386663410886621587438399 : Int) * 1483524355988587220610643394560 - (-2076726136929030492103092259767 : Int) * 1854405444985734025763304243200) * (7417621779942936103053216972800 : Int) = (-2810082862008491085970888454761 : Int) * 1854405444985734025763304243200 * 1483524355988587220610643394560 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi))) = N3.frac (-2810082862008491085970888454761) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (148352435598858722061064339456000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-562016572406453023272170228217 : Int) * (148352435598858722061064339456000000000000 : Int) = (-12215967410602495750476262521354895244359 : Int) * 300000000000 * 1483524355988587220610643394560 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)))) = N3.frac (-12215967410602495750476262521354895244359) (148352435598858722061064339456000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (2225286533982880830915965091840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-2810082862008491085970888454761 : Int) * (2225286533982880830915965091840000000000000 : Int) = (-183239511157487182431608581178976997003141 : Int) * 300000000000 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)))) = N3.frac (-183239511157487182431608581178976997003141) (2225286533982880830915965091840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (6264883260086939276227379200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (148352435598858722061064339456000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (41672032471589528668838297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-2412723657482257196274084526482126215767 : Int) * 148352435598858722061064339456000000000000 + (-12215967410602495750476262521354895244359 : Int) * 6264883260086939276227379200000000000000) * (41672032471589528668838297600000000000000 : Int) = (-19480130230275939932091737109115630346551 : Int) * 6264883260086939276227379200000000000000 * 148352435598858722061064339456000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo))))) = N3.frac (-19480130230275939932091737109115630346551) (41672032471589528668838297600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (3758929956052163565736427520000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (2225286533982880830915965091840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (29670487119771744412212867891200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-1447634194481674834233868843395910300427 : Int) * 2225286533982880830915965091840000000000000 + (-183239511157487182431608581178976997003141 : Int) * 3758929956052163565736427520000000000000) * (29670487119771744412212867891200000000000 : Int) = (-13869852723875182457307452486258078598079 : Int) * 3758929956052163565736427520000000000000 * 2225286533982880830915965091840000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi))))) = N3.frac (-13869852723875182457307452486258078598079) (29670487119771744412212867891200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-15412294733840699684449601998069 : Int) * 1854405444985734025763304243200 - (-3298428386663410886621587438399 : Int) * 7417621779942936103053216972800) * (7417621779942936103053216972800 : Int) = (-2218581187187056137963252244473 : Int) * 7417621779942936103053216972800 * 1854405444985734025763304243200 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo))) = N3.frac (-2218581187187056137963252244473) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (83344064943179057337676595200 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-173171850859878787335535133763 : Int) * 3708810889971468051526608486400 - (-6596856773333840332474891173379 : Int) * 83344064943179057337676595200) * (7417621779942936103053216972800 : Int) = (-2218581179861531407912844558149 : Int) * 83344064943179057337676595200 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi))) = N3.frac (-2218581179861531407912844558149) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (3708810889971468051526608486400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-2218581187187056137963252244473 : Int) * (3708810889971468051526608486400000000000000 : Int) = (-4945613680435586680688711972185405188597 : Int) * 500000000000 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)))) = N3.frac (-4945613680435586680688711972185405188597) (3708810889971468051526608486400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (3708810889971468051526608486400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-2218581179861531407912844558149 : Int) * (3708810889971468051526608486400000000000000 : Int) = (-4945613664105683799270338267110916271761 : Int) * 500000000000 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)))) = N3.frac (-4945613664105683799270338267110916271761) (3708810889971468051526608486400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (41672032471589528668838297600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (3708810889971468051526608486400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (71323286345605154837050163200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-19480130230275939932091737109115630346551 : Int) * 3708810889971468051526608486400000000000000 + (-4945613680435586680688711972185405188597 : Int) * 41672032471589528668838297600000000000000) * (71323286345605154837050163200000000000000 : Int) = (-33436100080288350781477948359297625115993 : Int) * 41672032471589528668838297600000000000000 * 3708810889971468051526608486400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo))))) = N3.frac (-33436100080288350781477948359297625115993) (71323286345605154837050163200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (29670487119771744412212867891200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (3708810889971468051526608486400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (927202722492867012881652121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-13869852723875182457307452486258078598079 : Int) * 3708810889971468051526608486400000000000000 + (-4945613664105683799270338267110916271761 : Int) * 29670487119771744412212867891200000000000) * (927202722492867012881652121600000000000000 : Int) = (-434669301037125872740675474762342685257909 : Int) * 29670487119771744412212867891200000000000 * 3708810889971468051526608486400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi))))) = N3.frac (-434669301037125872740675474762342685257909) (927202722492867012881652121600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (83344064943179057337676595200 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (40095252864556411367855226880 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-8615172531388161570241182436271 : Int) * 83344064943179057337676595200 - (-173171850859878787335535133763 : Int) * 3708810889971468051526608486400) * (40095252864556411367855226880 : Int) = (-9827299114849249014160745771 : Int) * 3708810889971468051526608486400 * 83344064943179057337676595200 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo))) = N3.frac (-9827299114849249014160745771) (40095252864556411367855226880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (370881088997146805152660848640 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-861517253138329311427791738969 : Int) * 7417621779942936103053216972800 - (-15412294733840699684449601998069 : Int) * 370881088997146805152660848640) * (7417621779942936103053216972800 : Int) = (-1818050328925886544106232781311 : Int) * 370881088997146805152660848640 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi))) = N3.frac (-1818050328925886544106232781311) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (40095252864556411367855226880 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-9827299114849249014160745771 : Int) * (1 : Int) = (0 : Int) * 1 * 40095252864556411367855226880 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-1818050328925886544106232781311 : Int) * (1 : Int) = (0 : Int) * 1 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (71323286345605154837050163200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (71323286345605154837050163200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-33436100080288350781477948359297625115993 : Int) * 1 + (0 : Int) * 71323286345605154837050163200000000000000) * (71323286345605154837050163200000000000000 : Int) = (-33436100080288350781477948359297625115993 : Int) * 71323286345605154837050163200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo))))) = N3.frac (-33436100080288350781477948359297625115993) (71323286345605154837050163200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (927202722492867012881652121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (927202722492867012881652121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-434669301037125872740675474762342685257909 : Int) * 1 + (0 : Int) * 927202722492867012881652121600000000000000) * (927202722492867012881652121600000000000000 : Int) = (-434669301037125872740675474762342685257909 : Int) * 927202722492867012881652121600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi))))) = N3.frac (-434669301037125872740675474762342685257909) (927202722492867012881652121600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (74176217799429361030532169728 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-34569728521817042711766257639 : Int) * 1854405444985734025763304243200 - (-326029410209660259953853423201 : Int) * 74176217799429361030532169728) * (927202722492867012881652121600 : Int) = (-269106901417882903920151508887 : Int) * 74176217799429361030532169728 * 1854405444985734025763304243200 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))) = N3.frac (-269106901417882903920151508887) (927202722492867012881652121600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-1728486426085983679625047835369 : Int) * 3708810889971468051526608486400 - (-652058825782246320851486892983 : Int) * 3708810889971468051526608486400) * (1854405444985734025763304243200 : Int) = (-538213800151868679386780471193 : Int) * 3708810889971468051526608486400 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))) = N3.frac (-538213800151868679386780471193) (1854405444985734025763304243200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (463601361246433506440826060800 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (296704871197717444122128678912 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-284127466273205387072925967161 : Int) * 296704871197717444122128678912 - (-134721333344780484288538766647 : Int) * 463601361246433506440826060800) * (7417621779942936103053216972800 : Int) = (-1178006126751774085953346308401 : Int) * 463601361246433506440826060800 * 296704871197717444122128678912 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo))) = N3.frac (-1178006126751774085953346308401) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-2273019730182924743888593940707 : Int) * 7417621779942936103053216972800 - (-3368033333629249019139999259337 : Int) * 3708810889971468051526608486400) * (7417621779942936103053216972800 : Int) = (-1178006126736600468637188622077 : Int) * 3708810889971468051526608486400 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi))) = N3.frac (-1178006126736600468637188622077) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (927202722492867012881652121600 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-269106901417882903920151508887 : Int) * 7417621779942936103053216972800 + (-1178006126751774085953346308401 : Int) * 927202722492867012881652121600) * (7417621779942936103053216972800 : Int) = (-3330861338094837317314558379497 : Int) * 927202722492867012881652121600 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo)))) = N3.frac (-3330861338094837317314558379497) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (1854405444985734025763304243200 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (570586290764841238696401305600 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-538213800151868679386780471193 : Int) * 7417621779942936103053216972800 + (-1178006126736600468637188622077 : Int) * 1854405444985734025763304243200) * (570586290764841238696401305600 : Int) = (-256220102103390398937254654373 : Int) * 1854405444985734025763304243200 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi)))) = N3.frac (-256220102103390398937254654373) (570586290764841238696401305600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (88424942254339886940160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-43002065369025000 : Int) * (157148464642155793327314923 : Int) * (88424942254339886940160000000000000000 : Int) = (-270308341967355893174372169077135378403 : Int) * 33731438543067889 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G009082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-270308341967355893174372169077135378403) (88424942254339886940160000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (707399538034719095521280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-43002065369025000 : Int) * (1257187716482548928405104471 : Int) * (707399538034719095521280000000000000000 : Int) = (-2162466734612713498397170683937051696431 : Int) * 33731438543067889 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G009082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-2162466734612713498397170683937051696431) (707399538034719095521280000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (3708810889971468051526608486400 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-6712684169190934175112624610783 : Int) * 3708810889971468051526608486400 - (-2273019730182924743888593940707 : Int) * 7417621779942936103053216972800) * (7417621779942936103053216972800 : Int) = (-2166644708825084687335436729369 : Int) * 7417621779942936103053216972800 * 3708810889971468051526608486400 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo))) = N3.frac (-2166644708825084687335436729369) (7417621779942936103053216972800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (463601361246433506440826060800 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-6712684169181197263186094517621 : Int) * 463601361246433506440826060800 - (-284127466273205387072925967161 : Int) * 7417621779942936103053216972800) * (1483524355988587220610643394560 : Int) = (-433328941761982214003855808609 : Int) * 7417621779942936103053216972800 * 463601361246433506440826060800 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi))) = N3.frac (-433328941761982214003855808609) (1483524355988587220610643394560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (88424942254339886940160000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (45273570434222022113361920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-270308341967355893174372169077135378403 : Int) * 7417621779942936103053216972800 + (-2166644708825084687335436729369 : Int) * 88424942254339886940160000000000000000) * (45273570434222022113361920000000000000000 : Int) = (-151622020921423697086378628261395901632961 : Int) * 88424942254339886940160000000000000000 * 7417621779942936103053216972800 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)))) = N3.frac (-151622020921423697086378628261395901632961) (45273570434222022113361920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (707399538034719095521280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (1483524355988587220610643394560 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (3482582341094001701027840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-2162466734612713498397170683937051696431 : Int) * 1483524355988587220610643394560 + (-433328941761982214003855808609 : Int) * 707399538034719095521280000000000000000) * (3482582341094001701027840000000000000000 : Int) = (-11663232373019887020626312497110116434593 : Int) * 707399538034719095521280000000000000000 * 1483524355988587220610643394560 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)))) = N3.frac (-11663232373019887020626312497110116434593) (3482582341094001701027840000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (45273570434222022113361920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (45273570434222022113361920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-151622020921423697086378628261395901632961 : Int) * 1 + (0 : Int) * 45273570434222022113361920000000000000000) * (45273570434222022113361920000000000000000 : Int) = (-151622020921423697086378628261395901632961 : Int) * 45273570434222022113361920000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)))) + (0 : Rat)) = N3.frac (-151622020921423697086378628261395901632961) (45273570434222022113361920000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (3482582341094001701027840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (3482582341094001701027840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-11663232373019887020626312497110116434593 : Int) * 1 + (0 : Int) * 3482582341094001701027840000000000000000) * (3482582341094001701027840000000000000000 : Int) = (-11663232373019887020626312497110116434593 : Int) * 3482582341094001701027840000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)))) + (0 : Rat)) = N3.frac (-11663232373019887020626312497110116434593) (3482582341094001701027840000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (7417621779942936103053216972800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (3482582341094001701027840000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (11318392608555505528340480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-3330861338094837317314558379497 : Int) * 3482582341094001701027840000000000000000 - (-11663232373019887020626312497110116434593 : Int) * 7417621779942936103053216972800) * (11318392608555505528340480000000000000000 : Int) = (32823014156872070992519893088299223627271 : Int) * 7417621779942936103053216972800 * 3482582341094001701027840000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)))) + (0 : Rat))) = N3.frac (32823014156872070992519893088299223627271) (11318392608555505528340480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (570586290764841238696401305600 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (45273570434222022113361920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (5659196304277752764170240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-256220102103390398937254654373 : Int) * 45273570434222022113361920000000000000000 - (-151622020921423697086378628261395901632961 : Int) * 570586290764841238696401305600) * (5659196304277752764170240000000000000000 : Int) = (16411507095658861804540988119123920077167 : Int) * 570586290764841238696401305600 * 45273570434222022113361920000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)))) + (0 : Rat))) = N3.frac (16411507095658861804540988119123920077167) (5659196304277752764170240000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (278160816747860103864495636480000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (139080408373930051932247818240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-22516542978577689430136609429395876145117 : Int) * (139080408373930051932247818240000000000000 : Int) = (-22516542978577689430136609429395876145117 : Int) * 1 * 278160816747860103864495636480000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo)))))) = N3.frac (-22516542978577689430136609429395876145117) (139080408373930051932247818240000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (1390804083739300519322478182400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (695402041869650259661239091200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-112582711596513085998166882533870288318209 : Int) * (695402041869650259661239091200000000000000 : Int) = (-112582711596513085998166882533870288318209 : Int) * 1 * 1390804083739300519322478182400000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi)))))) = N3.frac (-112582711596513085998166882533870288318209) (695402041869650259661239091200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (11318392608555505528340480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (695402041869650259661239091200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (17385051046741256491530977280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((32823014156872070992519893088299223627271 : Int) * 695402041869650259661239091200000000000000 - (-112582711596513085998166882533870288318209 : Int) * 11318392608555505528340480000000000000000) * (17385051046741256491530977280000000000000000 : Int) = (53230717534868328194464727846974364699443481 : Int) * 11318392608555505528340480000000000000000 * 695402041869650259661239091200000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))))))) = N3.frac (53230717534868328194464727846974364699443481) (17385051046741256491530977280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (5659196304277752764170240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (139080408373930051932247818240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (17385051046741256491530977280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((16411507095658861804540988119123920077167 : Int) * 139080408373930051932247818240000000000000 - (-22516542978577689430136609429395876145117 : Int) * 5659196304277752764170240000000000000000) * (17385051046741256491530977280000000000000000 : Int) = (53230717670186234642316991680623166995196649 : Int) * 5659196304277752764170240000000000000000 * 139080408373930051932247818240000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))))))) = N3.frac (53230717670186234642316991680623166995196649) (17385051046741256491530977280000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (17385051046741256491530977280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (927202722492867012881652121600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (5349246475920386612778762240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((53230717534868328194464727846974364699443481 : Int) * 927202722492867012881652121600000000000000 - (-434669301037125872740675474762342685257909 : Int) * 17385051046741256491530977280000000000000000) * (5349246475920386612778762240000000000000000 : Int) = (18886389824404442556416120922697935399393623 : Int) * 17385051046741256491530977280000000000000000 * 927202722492867012881652121600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)))))) = N3.frac (18886389824404442556416120922697935399393623) (5349246475920386612778762240000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (17385051046741256491530977280000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (71323286345605154837050163200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (69540204186965025966123909120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((53230717670186234642316991680623166995196649 : Int) * 71323286345605154837050163200000000000000 - (-33436100080288350781477948359297625115993 : Int) * 17385051046741256491530977280000000000000000) * (69540204186965025966123909120000000000000000 : Int) = (245523068259026080581208966372807852468879771 : Int) * 17385051046741256491530977280000000000000000 * 71323286345605154837050163200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)))))) = N3.frac (245523068259026080581208966372807852468879771) (69540204186965025966123909120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (137689794523 : Int) * (274877906944 : Int) = (137689794523 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G009082FS48.d.lo) = N3.frac (137689794523) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (275379589893 : Int) * (549755813888 : Int) = (275379589893 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G009082FS48.d.hi) = N3.frac (275379589893) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (5349246475920386612778762240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (5349246475920386612778762240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((18886389824404442556416120922697935399393623 : Int) * 549755813888 - (275379589893 : Int) * 5349246475920386612778762240000000000000000) * (5349246475920386612778762240000000000000000 : Int) = (16206885099647432357124607688947935399393623 : Int) * 5349246475920386612778762240000000000000000 * 549755813888 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G009082FS48.d.hi)) = N3.frac (16206885099647432357124607688947935399393623) (5349246475920386612778762240000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (69540204186965025966123909120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (69540204186965025966123909120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((245523068259026080581208966372807852468879771 : Int) * 274877906944 - (137689794523 : Int) * 69540204186965025966123909120000000000000000) * (69540204186965025966123909120000000000000000 : Int) = (210689506944324429662838676770307852468879771 : Int) * 69540204186965025966123909120000000000000000 * 274877906944 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G009082FS48.d.lo)) = N3.frac (210689506944324429662838676770307852468879771) (69540204186965025966123909120000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G009082D.lo = N3.frac (16206885099647432357124607688947935399393623) (5349246475920386612778762240000000000000000) := by simp only [q11EdgeS005G009082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G009082D.hi = N3.frac (210689506944324429662838676770307852468879771) (69540204186965025966123909120000000000000000) := by simp only [q11EdgeS005G009082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (5349246475920386612778762240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (5349246475920386612778762240000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (16206885099647432357124607688947935399393623 : Int) * 5349246475920386612778762240000000000000000 = (16206885099647432357124607688947935399393623 : Int) * 5349246475920386612778762240000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.lo)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G009082FS48.d.hi)) = q11EdgeS005G009082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (69540204186965025966123909120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (69540204186965025966123909120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (210689506944324429662838676770307852468879771 : Int) * 69540204186965025966123909120000000000000000 = (210689506944324429662838676770307852468879771 : Int) * 69540204186965025966123909120000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E2.l.hi) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E2.a.hi)))) - (((q11EdgeS005G009082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * q11EdgeS005G009082E0.l.lo) + (q11EdgeS005G009082Yp * q11EdgeS005G009082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 0 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 5 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 6 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 7 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082PE.getD 8 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 0 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 1 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 2 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 4 dflt).l.hi) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G009082Xp * (q11EdgeS005G009082FE.getD 3 dflt).l.lo) + (q11EdgeS005G009082Yp * (q11EdgeS005G009082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G009082FS48.d.lo)) = q11EdgeS005G009082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G009082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G009082C q11LiteralS005G009082S = q11EdgeS005G009082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G009082C q11LiteralS005G009082S q11EdgeS005G009082X q11EdgeS005G009082Y q11EdgeS005G009082PE q11EdgeS005G009082FE q11EdgeS005G009082E0 q11EdgeS005G009082E2 q11LiteralS005G009082FS48 q11EdgeS005G009082W
    q11EdgeS005G009082X_exact q11EdgeS005G009082Y_exact q11EdgeS005G009082PE_exact q11EdgeS005G009082FE_exact q11EdgeS005G009082E0_exact q11EdgeS005G009082E2_exact q11LiteralS005G009082FS48_exact q11EdgeS005G009082WCore_exact
theorem q11EdgeS005G009082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G009082C q11LiteralS005G009082S = (q11EdgeS005G009082W, q11EdgeS005G009082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G009082C q11LiteralS005G009082S q11EdgeS005G009082X q11EdgeS005G009082Y q11EdgeS005G009082Xp q11EdgeS005G009082Yp q11EdgeS005G009082PE q11EdgeS005G009082FE q11EdgeS005G009082E0 q11EdgeS005G009082E2 q11LiteralS005G009082FS48 q11EdgeS005G009082W q11EdgeS005G009082D
    q11EdgeS005G009082X_exact q11EdgeS005G009082Y_exact q11EdgeS005G009082Xp_exact q11EdgeS005G009082Yp_exact q11EdgeS005G009082PE_exact q11EdgeS005G009082FE_exact q11EdgeS005G009082E0_exact q11EdgeS005G009082E2_exact q11LiteralS005G009082FS48_exact q11EdgeS005G009082WCore_exact q11EdgeS005G009082DCore_exact
def q11EdgeS005G009082TAtanMagnitude : Rat := ((134560167 : Rat) / 125000000)
def q11EdgeS005G009082TAtanReduced : Rat := ((125000000 : Rat) / 134560167)
def q11EdgeS005G009082TAtanRatio : Rat := ((96319499 : Rat) / 913240668)
def q11EdgeS005G009082TAtanDown : Rat := ((115965498299 : Rat) / 1099511627776)
def q11EdgeS005G009082TAtanUp : Rat := ((28991374575 : Rat) / 274877906944)
def q11EdgeS005G009082TAtanIndex : Nat := 3
theorem q11EdgeS005G009082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G009082T = q11EdgeS005G009082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G009082T = N3.frac (134560167) (125000000) := by simp only [q11LiteralS005G009082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (125000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 125000000 ≤ (134560167 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G009082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082TAtanMagnitude = N3.frac (134560167) (125000000) := by simp only [q11EdgeS005G009082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (134560167 : Int) * 125000000 = (134560167 : Int) * 125000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G009082T = q11EdgeS005G009082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G009082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082TAtanMagnitude = q11EdgeS005G009082TAtanReduced := by
  have hBridge1 : q11EdgeS005G009082TAtanMagnitude = N3.frac (134560167) (125000000) := by simp only [q11EdgeS005G009082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G009082TAtanReduced = N3.frac (125000000) (134560167) := by simp only [q11EdgeS005G009082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (125000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 125000000 < (134560167 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G009082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (125000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (134560167 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (134560167 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 125000000 * (134560167 : Int) = (125000000 : Int) * 1 * (134560167 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G009082TAtanMagnitude) = N3.frac (125000000) (134560167) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G009082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G009082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G009082TAtanMagnitude) = N3.frac (125000000) (134560167) := hBridge14.trans hBridge13
  have hInt16 : (134560167 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (134560167 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125000000 : Int) * 134560167 = (125000000 : Int) * 134560167 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G009082TAtanMagnitude) = q11EdgeS005G009082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G009082TAtanIndex_exact : atIdx q11EdgeS005G009082TAtanReduced = q11EdgeS005G009082TAtanIndex := by
  have hBridge1 : q11EdgeS005G009082TAtanReduced = N3.frac (125000000) (134560167) := by simp only [q11EdgeS005G009082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (134560167 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 134560167 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (134560167 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 134560167 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (134560167 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 134560167 ≤ (125000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G009082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G009082TAtanIndex]
theorem q11EdgeS005G009082TAtanRatio_exact : (q11EdgeS005G009082TAtanReduced - (q11EdgeS005G009082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082TAtanReduced * ((q11EdgeS005G009082TAtanIndex : Rat) / 4)) = q11EdgeS005G009082TAtanRatio := by
  have hBridge1 : q11EdgeS005G009082TAtanReduced = N3.frac (125000000) (134560167) := by simp only [q11EdgeS005G009082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G009082TAtanRatio = N3.frac (96319499) (913240668) := by simp only [q11EdgeS005G009082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G009082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G009082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G009082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G009082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (134560167 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (538240668 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((125000000 : Int) * 4 - (3 : Int) * 134560167) * (538240668 : Int) = (96319499 : Int) * 134560167 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G009082TAtanReduced - ((q11EdgeS005G009082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (96319499) (538240668) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (134560167 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44853389 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (125000000 : Int) * (3 : Int) * (44853389 : Int) = (31250000 : Int) * 134560167 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G009082TAtanReduced * ((q11EdgeS005G009082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (31250000) (44853389) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44853389 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (44853389 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44853389 + (31250000 : Int) * 1) * (44853389 : Int) = (76103389 : Int) * 1 * 44853389 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G009082TAtanReduced * ((q11EdgeS005G009082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (76103389) (44853389) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (538240668 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (44853389 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (913240668 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (76103389 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (96319499 : Int) * 44853389 * (913240668 : Int) = (96319499 : Int) * 538240668 * (76103389 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G009082TAtanReduced - ((q11EdgeS005G009082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082TAtanReduced * ((q11EdgeS005G009082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (96319499) (913240668) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (913240668 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (913240668 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (96319499 : Int) * 913240668 = (96319499 : Int) * 913240668 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082TAtanReduced - ((q11EdgeS005G009082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082TAtanReduced * ((q11EdgeS005G009082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082TAtanDown_exact : rdn q11EdgeS005G009082TAtanRatio = q11EdgeS005G009082TAtanDown := by
  have hBridge1 : q11EdgeS005G009082TAtanRatio = N3.frac (96319499) (913240668) := by simp only [q11EdgeS005G009082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (913240668 : Nat) := by decide +kernel
  have hInt3 : (115965498299 : Int) * 913240668 ≤ (96319499 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (96319499 : Int) * 1099511627776 < ((115965498299 : Int)+1) * 913240668 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G009082TAtanRatio * (1099511627776 : Rat)⌋ = (115965498299 : Int) := N3.floor_mul (115965498299 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G009082TAtanRatio) = N3.frac (115965498299) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (115965498299 : Int) * 1099511627776 = (115965498299 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G009082TAtanRatio) = q11EdgeS005G009082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G009082TAtanUp_exact : rup q11EdgeS005G009082TAtanRatio = q11EdgeS005G009082TAtanUp := by
  have hBridge1 : q11EdgeS005G009082TAtanRatio = N3.frac (96319499) (913240668) := by simp only [q11EdgeS005G009082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G009082TAtanRatio) = N3.frac (-96319499) (913240668) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (96319499) (913240668))
  have hInt3 : 0 < (913240668 : Nat) := by decide +kernel
  have hInt4 : (-115965498300 : Int) * 913240668 ≤ (-96319499 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-96319499 : Int) * 1099511627776 < ((-115965498300 : Int)+1) * 913240668 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G009082TAtanRatio) * (1099511627776 : Rat)⌋ = (-115965498300 : Int) := N3.floor_mul (-115965498300 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G009082TAtanRatio) = N3.frac (115965498300) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082TAtanUp = N3.frac (28991374575) (274877906944) := by simp only [q11EdgeS005G009082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (115965498300 : Int) * 274877906944 = (28991374575 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G009082TAtanRatio) = q11EdgeS005G009082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G009082TAtanH0 : Rat := ((1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G009082TAtanH1 : Rat := ((350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G009082TAtanH2 : Rat := ((173539937144413837010141649383786451608189653454862485502370212990825272299 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G009082TAtanH3 : Rat := ((143448218006450564324834931115732410889706322070735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G009082TAtanH4 : Rat := ((13177152044599302574727327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082TAtanP1 : Rat := ((13447996795735371893401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082TAtanP2 : Rat := ((180848617818108829756720231121194171707346801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082TAtanP3 : Rat := ((2432051632931098426033430813392754204256514340950100316913510360201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082TAtanP4 : Rat := ((32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082TAtanP5 : Rat := ((439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082TAtanP6 : Rat := ((5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082TAtanH6_exact : hsum (-q11EdgeS005G009082TAtanDown ^ 2) 6 0 = q11EdgeS005G009082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G009082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G009082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G009082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G009082TAtanH5_exact : hsum (-q11EdgeS005G009082TAtanDown ^ 2) 5 1 = q11EdgeS005G009082TAtanH5 := by
  have hBridge1 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (-13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-13447996795735371893401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH6)) = q11EdgeS005G009082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G009082TAtanDown ^ 2) 5 0 q11EdgeS005G009082TAtanH6 q11EdgeS005G009082TAtanH5
    q11EdgeS005G009082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_692d2564ee6add5c : q11EdgeS005G009082TAtanH4 = N3.frac (13177152044599302574727327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanH4_exact : hsum (-q11EdgeS005G009082TAtanDown ^ 2) 4 2 = q11EdgeS005G009082TAtanH4 := by
  have hBridge1 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (-13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-13447996795735371893401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13447996795735371893401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH5) = N3.frac (-13447996795735371893401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13447996795735371893401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13177152044599302574727327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH5)) = N3.frac (13177152044599302574727327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082TAtanH4 = N3.frac (13177152044599302574727327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_692d2564ee6add5c
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13177152044599302574727327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13177152044599302574727327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH5)) = q11EdgeS005G009082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G009082TAtanDown ^ 2) 4 1 q11EdgeS005G009082TAtanH5 q11EdgeS005G009082TAtanH4
    q11EdgeS005G009082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5fcd41a9b2970bb5 : q11EdgeS005G009082TAtanH3 = N3.frac (143448218006450564324834931115732410889706322070735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanH3_exact : hsum (-q11EdgeS005G009082TAtanDown ^ 2) 3 3 = q11EdgeS005G009082TAtanH3 := by
  have hBridge1 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (-13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082TAtanH4 = N3.frac (13177152044599302574727327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_692d2564ee6add5c
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-13447996795735371893401 : Int) * (13177152044599302574727327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-177206298472689225332838189025658293747285669127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH4) = N3.frac (-177206298472689225332838189025658293747285669127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-177206298472689225332838189025658293747285669127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143448218006450564324834931115732410889706322070735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH4)) = N3.frac (143448218006450564324834931115732410889706322070735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082TAtanH3 = N3.frac (143448218006450564324834931115732410889706322070735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5fcd41a9b2970bb5
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (143448218006450564324834931115732410889706322070735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143448218006450564324834931115732410889706322070735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH4)) = q11EdgeS005G009082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G009082TAtanDown ^ 2) 3 2 q11EdgeS005G009082TAtanH4 q11EdgeS005G009082TAtanH3
    q11EdgeS005G009082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_4e2b1f2204f97662 : q11EdgeS005G009082TAtanH2 = N3.frac (173539937144413837010141649383786451608189653454862485502370212990825272299) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanH2_exact : hsum (-q11EdgeS005G009082TAtanDown ^ 2) 2 4 = q11EdgeS005G009082TAtanH2 := by
  have hBridge1 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (-13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082TAtanH3 = N3.frac (143448218006450564324834931115732410889706322070735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5fcd41a9b2970bb5
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-13447996795735371893401 : Int) * (143448218006450564324834931115732410889706322070735 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-275584453729242323720960637952496291746250467164758270333760187428817105 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH3) = N3.frac (-275584453729242323720960637952496291746250467164758270333760187428817105) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-275584453729242323720960637952496291746250467164758270333760187428817105 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173539937144413837010141649383786451608189653454862485502370212990825272299 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH3)) = N3.frac (173539937144413837010141649383786451608189653454862485502370212990825272299) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082TAtanH2 = N3.frac (173539937144413837010141649383786451608189653454862485502370212990825272299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e2b1f2204f97662
  have hInt23 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (173539937144413837010141649383786451608189653454862485502370212990825272299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173539937144413837010141649383786451608189653454862485502370212990825272299 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH3)) = q11EdgeS005G009082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G009082TAtanDown ^ 2) 2 3 q11EdgeS005G009082TAtanH3 q11EdgeS005G009082TAtanH2
    q11EdgeS005G009082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_60f1b9500b2aa624 : q11EdgeS005G009082TAtanH1 = N3.frac (350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanH1_exact : hsum (-q11EdgeS005G009082TAtanDown ^ 2) 1 5 = q11EdgeS005G009082TAtanH1 := by
  have hBridge1 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (-13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082TAtanH2 = N3.frac (173539937144413837010141649383786451608189653454862485502370212990825272299) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4e2b1f2204f97662
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-13447996795735371893401 : Int) * (173539937144413837010141649383786451608189653454862485502370212990825272299 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2333764518650195124424615415901625199737921183242917069060608856258048522482281109237077026198899 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH2) = N3.frac (-2333764518650195124424615415901625199737921183242917069060608856258048522482281109237077026198899) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2333764518650195124424615415901625199737921183242917069060608856258048522482281109237077026198899 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH2)) = N3.frac (350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082TAtanH1 = N3.frac (350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60f1b9500b2aa624
  have hInt23 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH2)) = q11EdgeS005G009082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G009082TAtanDown ^ 2) 1 4 q11EdgeS005G009082TAtanH2 q11EdgeS005G009082TAtanH1
    q11EdgeS005G009082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_5fea9798dc68f0d1 : q11EdgeS005G009082TAtanH0 = N3.frac (1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanH0_exact : hsum (-q11EdgeS005G009082TAtanDown ^ 2) 0 6 = q11EdgeS005G009082TAtanH0 := by
  have hBridge1 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (-13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082TAtanH1 = N3.frac (350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_60f1b9500b2aa624
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (-13447996795735371893401 : Int) * (350104096408299968470753966102074473709708325005604789972201256434408206231323409644551667318336141 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4708198766672645699656518178760143111845981992426010379977634503963867261220538138289663293653179772900324395212137705541 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH1) = N3.frac (-4708198766672645699656518178760143111845981992426010379977634503963867261220538138289663293653179772900324395212137705541) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4708198766672645699656518178760143111845981992426010379977634503963867261220538138289663293653179772900324395212137705541 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH1)) = N3.frac (1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082TAtanH0 = N3.frac (1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fea9798dc68f0d1
  have hInt23 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt25 : (1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G009082TAtanDown ^ 2)) * q11EdgeS005G009082TAtanH1)) = q11EdgeS005G009082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G009082TAtanDown ^ 2) 0 5 q11EdgeS005G009082TAtanH1 q11EdgeS005G009082TAtanH0
    q11EdgeS005G009082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G009082TAtanP0_exact : (q11EdgeS005G009082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G009082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_e9689978d068235c : q11EdgeS005G009082TAtanP1 = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanP1_exact : (q11EdgeS005G009082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082TAtanP1 := by
  have hBridge1 : q11EdgeS005G009082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge9 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (13447996795735371893401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G009082TAtanP0 * (q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G009082TAtanP1 = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e9689978d068235c
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13447996795735371893401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13447996795735371893401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082TAtanP0 * (q11EdgeS005G009082TAtanDown ^ 2)) = q11EdgeS005G009082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082TAtanDown ^ 2) 0 q11EdgeS005G009082TAtanP0 q11EdgeS005G009082TAtanP1 q11EdgeS005G009082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_4e610fc237efe915 : q11EdgeS005G009082TAtanP2 = N3.frac (180848617818108829756720231121194171707346801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanP2_exact : (q11EdgeS005G009082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082TAtanP2 := by
  have hBridge1 : q11EdgeS005G009082TAtanP1 = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e9689978d068235c
  have hBridge2 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge9 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (13447996795735371893401 : Int) * (13447996795735371893401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (180848617818108829756720231121194171707346801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G009082TAtanP1 * (q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (180848617818108829756720231121194171707346801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G009082TAtanP2 = N3.frac (180848617818108829756720231121194171707346801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e610fc237efe915
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180848617818108829756720231121194171707346801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (180848617818108829756720231121194171707346801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082TAtanP1 * (q11EdgeS005G009082TAtanDown ^ 2)) = q11EdgeS005G009082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082TAtanDown ^ 2) 1 q11EdgeS005G009082TAtanP1 q11EdgeS005G009082TAtanP2 q11EdgeS005G009082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_573b302796d0738a : q11EdgeS005G009082TAtanP3 = N3.frac (2432051632931098426033430813392754204256514340950100316913510360201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanP3_exact : (q11EdgeS005G009082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082TAtanP3 := by
  have hBridge1 : q11EdgeS005G009082TAtanP2 = N3.frac (180848617818108829756720231121194171707346801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4e610fc237efe915
  have hBridge2 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge9 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (180848617818108829756720231121194171707346801 : Int) * (13447996795735371893401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2432051632931098426033430813392754204256514340950100316913510360201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G009082TAtanP2 * (q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (2432051632931098426033430813392754204256514340950100316913510360201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G009082TAtanP3 = N3.frac (2432051632931098426033430813392754204256514340950100316913510360201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_573b302796d0738a
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2432051632931098426033430813392754204256514340950100316913510360201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2432051632931098426033430813392754204256514340950100316913510360201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082TAtanP2 * (q11EdgeS005G009082TAtanDown ^ 2)) = q11EdgeS005G009082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082TAtanDown ^ 2) 2 q11EdgeS005G009082TAtanP2 q11EdgeS005G009082TAtanP3 q11EdgeS005G009082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_d7b9956301958eca : q11EdgeS005G009082TAtanP4 = N3.frac (32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanP4_exact : (q11EdgeS005G009082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082TAtanP4 := by
  have hBridge1 : q11EdgeS005G009082TAtanP3 = N3.frac (2432051632931098426033430813392754204256514340950100316913510360201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_573b302796d0738a
  have hBridge2 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge9 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (2432051632931098426033430813392754204256514340950100316913510360201 : Int) * (13447996795735371893401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G009082TAtanP3 * (q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G009082TAtanP4 = N3.frac (32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7b9956301958eca
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082TAtanP3 * (q11EdgeS005G009082TAtanDown ^ 2)) = q11EdgeS005G009082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082TAtanDown ^ 2) 3 q11EdgeS005G009082TAtanP3 q11EdgeS005G009082TAtanP4 q11EdgeS005G009082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_c2df818d095e3462 : q11EdgeS005G009082TAtanP5 = N3.frac (439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanP5_exact : (q11EdgeS005G009082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082TAtanP5 := by
  have hBridge1 : q11EdgeS005G009082TAtanP4 = N3.frac (32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d7b9956301958eca
  have hBridge2 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge9 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (32706222566720390503284657834286896582432945382806802361174356555491921813733438884933601 : Int) * (13447996795735371893401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G009082TAtanP4 * (q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G009082TAtanP5 = N3.frac (439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2df818d095e3462
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082TAtanP4 * (q11EdgeS005G009082TAtanDown ^ 2)) = q11EdgeS005G009082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082TAtanDown ^ 2) 4 q11EdgeS005G009082TAtanP4 q11EdgeS005G009082TAtanP5 q11EdgeS005G009082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_bc1ee3c2314ed62d : q11EdgeS005G009082TAtanP6 = N3.frac (5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanP6_exact : (q11EdgeS005G009082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082TAtanP6 := by
  have hBridge1 : q11EdgeS005G009082TAtanP5 = N3.frac (439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c2df818d095e3462
  have hBridge2 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (115965498299 : Int) * (115965498299 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13447996795735371893401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G009082TAtanDown ^ 2) = (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanDown) := pow_two q11EdgeS005G009082TAtanDown
  have hBridge9 : (q11EdgeS005G009082TAtanDown ^ 2) = N3.frac (13447996795735371893401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (439833176277863721964204203143516364492328686046863917378547038398561788229577844178040853033329335339535067001 : Int) * (13447996795735371893401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G009082TAtanP5 * (q11EdgeS005G009082TAtanDown ^ 2)) = N3.frac (5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G009082TAtanP6 = N3.frac (5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bc1ee3c2314ed62d
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082TAtanP5 * (q11EdgeS005G009082TAtanDown ^ 2)) = q11EdgeS005G009082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082TAtanDown ^ 2) 5 q11EdgeS005G009082TAtanP5 q11EdgeS005G009082TAtanP6 q11EdgeS005G009082TAtanP5_exact hBridge19
def q11EdgeS005G009082TAtanSeries : QI := ⟨((2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843 : Rat) / (6435 * 2 ^ 520)), ((2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G009082TAtanShifted : QI := ⟨((1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587 : Rat) / (613689422607421875 * 2 ^ 520)), ((1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G009082TAtanPositive : QI := ⟨((1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587 : Rat) / (613689422607421875 * 2 ^ 520)), ((1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G009082TAtanValue : QI := ⟨((904033525991 : Rat) / 1099511627776), ((904033525993 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c10197c56f51db3f : q11EdgeS005G009082TAtanSeries.lo = N3.frac (2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_0637b8e8ae0737f3 : q11EdgeS005G009082TAtanSeries.hi = N3.frac (2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G009082TAtanSeries_exact : atser q11EdgeS005G009082TAtanRatio = q11EdgeS005G009082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G009082TAtanRatio q11EdgeS005G009082TAtanDown q11EdgeS005G009082TAtanUp q11EdgeS005G009082TAtanH0 q11EdgeS005G009082TAtanP6 q11EdgeS005G009082TAtanSeries
    q11EdgeS005G009082TAtanDown_exact q11EdgeS005G009082TAtanUp_exact q11EdgeS005G009082TAtanH0_exact q11EdgeS005G009082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G009082TAtanSeries.lo = N3.frac (2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c10197c56f51db3f
      have hBridge3 : q11EdgeS005G009082TAtanSeries.hi = N3.frac (2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0637b8e8ae0737f3
      have hBridge4 : q11EdgeS005G009082TAtanDown = N3.frac (115965498299) (1099511627776) := by simp only [q11EdgeS005G009082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G009082TAtanUp = N3.frac (28991374575) (274877906944) := by simp only [q11EdgeS005G009082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G009082TAtanH0 = N3.frac (1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5fea9798dc68f0d1
      have hBridge7 : q11EdgeS005G009082TAtanP6 = N3.frac (5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bc1ee3c2314ed62d
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (115965498299 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt15 : (115965498299 : Int) * (1273505490886347106180023471962730734681358385458039628471198746983656705637115853203384786580015046787871745731297871515579 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (147682698837147845344043084325674125204086086155843680871351390263824173078360902185923052169187212935673346343432983830302197076500121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanH0) = N3.frac (147682698837147845344043084325674125204086086155843680871351390263824173078360902185923052169187212935673346343432983830302197076500121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (115965498299 : Int) * (5914875145242822318041417671503802870334738037138538972705754182881451024806323005794975855915404576467396385306989025226560764760401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (685921443594453889464791257996322792531834381406399840066654344122451043735829457332961839761903918500226670949276384397722400455442421308057899 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanP6) = N3.frac (685921443594453889464791257996322792531834381406399840066654344122451043735829457332961839761903918500226670949276384397722400455442421308057899) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (685921443594453889464791257996322792531834381406399840066654344122451043735829457332961839761903918500226670949276384397722400455442421308057899 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (685921443594453889464791257996322792531834381406399840066654344122451043735829457332961839761903918500226670949276384397722400455442421308057899 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (685921443594453889464791257996322792531834381406399840066654344122451043735829457332961839761903918500226670949276384397722400455442421308057899) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt35 : ((147682698837147845344043084325674125204086086155843680871351390263824173078360902185923052169187212935673346343432983830302197076500121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (685921443594453889464791257996322792531834381406399840066654344122451043735829457332961839761903918500226670949276384397722400455442421308057899 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanH0) - ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt40 : ((147682698837147845344043084325674125204086086155843680871351390263824173078360902185923052169187212935673346343432983830302197076500121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (685921443594453889464791257996322792531834381406399840066654344122451043735829457332961839761903918500226670949276384397722400455442421308057899 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2320986560550131755311343284079645207136959507757910170739383165085578274320131604719016016890139219400890920467186143060972370491095602759244321548267333474853 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanH0) + ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (2320986560550131755311343284079645207136959507757910170739383165085578274320131604719016016890139219400890920467186143060972370491095602759244321548267333474853) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((28991374575 : Int) * 1099511627776 - (115965498299 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G009082TAtanUp - q11EdgeS005G009082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt50 : ((2320986560550131755311343284079645207136959507757910170739383165085578274320131604719016016890139219400890920467186143060972370491095602759244321548267333474853 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanH0) + ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G009082TAtanUp - q11EdgeS005G009082TAtanDown)) = N3.frac (2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt54 : (2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanH0) - ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G009082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt58 : (2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanH0) + ((q11EdgeS005G009082TAtanDown * q11EdgeS005G009082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G009082TAtanUp - q11EdgeS005G009082TAtanDown)) = q11EdgeS005G009082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_fb14bfbb376024d3 : q11EdgeS005G009082TAtanShifted.lo = N3.frac (1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_81e427f251e0627c : q11EdgeS005G009082TAtanShifted.hi = N3.frac (1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G009082TAtanShifted_exact : atanS q11EdgeS005G009082TAtanReduced = q11EdgeS005G009082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G009082TAtanReduced q11EdgeS005G009082TAtanRatio q11EdgeS005G009082TAtanIndex q11EdgeS005G009082TAtanSeries q11EdgeS005G009082TAtanShifted
    q11EdgeS005G009082TAtanIndex_exact q11EdgeS005G009082TAtanRatio_exact q11EdgeS005G009082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G009082TAtanShifted.lo = N3.frac (1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb14bfbb376024d3
      have hBridge3 : q11EdgeS005G009082TAtanShifted.hi = N3.frac (1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81e427f251e0627c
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
      have hBridge22 : q11EdgeS005G009082TAtanSeries.lo = N3.frac (2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c10197c56f51db3f
      have hBridge23 : q11EdgeS005G009082TAtanSeries.hi = N3.frac (2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0637b8e8ae0737f3
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt27 : ((321750554396642193401 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2320986560549452693082184774729075063791543148193303654701790829243912286519450378185717545727379587179526635587870918656732586870541857582793433551172356154843 : Int) * 500000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587 : Int) * 500000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G009082TAtanSeries.lo) = N3.frac (1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
      have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt32 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2320986560570220207232626694088585785310678532935402399787432254441356949355320871858321208655613389174104491301599629362738622109427810482740541664213310757413 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G009082TAtanSeries.hi) = N3.frac (1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt35 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt36 : (1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G009082TAtanSeries.lo) = q11EdgeS005G009082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt39 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
      have hInt40 : (1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G009082TAtanSeries.hi) = q11EdgeS005G009082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G009082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_2dc69a827de5a3f2 : q11EdgeS005G009082TAtanPositive.lo = N3.frac (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c109a84856f6659 : q11EdgeS005G009082TAtanPositive.hi = N3.frac (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082TAtanPositive_exact : atanP q11EdgeS005G009082TAtanMagnitude = q11EdgeS005G009082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082TAtanMagnitude q11EdgeS005G009082TAtanReduced q11EdgeS005G009082TAtanShifted q11EdgeS005G009082TAtanPositive q11EdgeS005G009082TAtanReduced_exact q11EdgeS005G009082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G009082TAtanMagnitude = N3.frac (134560167) (125000000) := by simp only [q11EdgeS005G009082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082TAtanShifted.lo = N3.frac (1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb14bfbb376024d3
  have hBridge3 : q11EdgeS005G009082TAtanShifted.hi = N3.frac (1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81e427f251e0627c
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (125000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 125000000 < (134560167 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G009082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1576834544698523150590739200940719246809113999295659894542193088584789624782274306887889637378930448487113833773977104987242853197609774660652237206944619349169804827690774293 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082TAtanShifted.hi) = N3.frac (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (1576834544696542606102544791967885521997837596768504673770193173149412909313810678133032273857276723784061104037881968274534810469110548799991536589208752525588399480245604587 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082TAtanShifted.lo) = N3.frac (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G009082TAtanPositive.lo = N3.frac (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2dc69a827de5a3f2
  have hBridge46 : q11EdgeS005G009082TAtanPositive.hi = N3.frac (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c109a84856f6659
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G009082TAtanShifted.hi) = q11EdgeS005G009082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G009082TAtanShifted.lo) = q11EdgeS005G009082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G009082TAtanValue_exact : atanI q11LiteralS005G009082T = q11EdgeS005G009082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G009082T q11EdgeS005G009082TAtanMagnitude q11EdgeS005G009082TAtanPositive q11EdgeS005G009082TAtanValue q11EdgeS005G009082TAtanMagnitude_exact q11EdgeS005G009082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G009082T = N3.frac (134560167) (125000000) := by simp only [q11LiteralS005G009082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082TAtanPositive.lo = N3.frac (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2dc69a827de5a3f2
  have hBridge3 : q11EdgeS005G009082TAtanPositive.hi = N3.frac (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c109a84856f6659
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (125000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 125000000 ≤ (134560167 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G009082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt10 : (904033525991 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95881922789912844474210639318754780790069969860096149467352134998656501673408460223470690491124959336714143546791980535904423470230296983817077406534740820431235604138688512 rfl
  have hInt11 : (1731933023652976410833970603040051961323662116980329613727490100939869968672683072056196926578196316010982855654287622785647034725209096111791158790000372671328040848330084587 : Int) * 1099511627776 < ((904033525991 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2010544933391254448879276930589805273661339186768616042565145860371205596312999615843913613920594365789881437689292925158526881117046953445999830097228715179568764395861311487 rfl
  have hBridge12 : (rdn q11EdgeS005G009082TAtanPositive.lo) = N3.frac (904033525991) 1099511627776 := root129_rdn_cert (904033525991 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : ((904033525993 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167086772286369083137579489400276588012214951600258723229387713728982093694850149197746835947505468735696297601481224271300154541012622420214164116624818511087553719878811647 rfl
  have hInt15 : (1731933023654956955332697146293791522601705957357027634771747062158390245101309190787903600589782081094372506912441356123988055359888746500924015930672625747058530733294071573 : Int) * 1099511627776 ≤ (904033525993 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1939340083894798210215908080508283466439194205028453468803110281640880004291557926869637468464213856390899283634603681423131150046264628009602743387138637488912446280121188352 rfl
  have hBridge16 : (rup q11EdgeS005G009082TAtanPositive.hi) = N3.frac (904033525993) 1099511627776 := root129_rup_cert (904033525993 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G009082TAtanValue.lo = N3.frac (904033525991) (1099511627776) := by simp only [q11EdgeS005G009082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G009082TAtanValue.hi = N3.frac (904033525993) (1099511627776) := by simp only [q11EdgeS005G009082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (904033525991 : Int) * 1099511627776 = (904033525991 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G009082TAtanPositive.lo) = q11EdgeS005G009082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (904033525993 : Int) * 1099511627776 = (904033525993 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G009082TAtanPositive.hi) = q11EdgeS005G009082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G009082T : QI := ⟨((904033525991 : Rat) / 549755813888), ((904033525993 : Rat) / 549755813888)⟩
theorem q11EdgeS005G009082T_exact : smul 2 (atanI q11LiteralS005G009082T) = q11EdgeS005G009082T := by
  exact q11TFromAtan082_exact q11LiteralS005G009082T q11EdgeS005G009082TAtanValue q11EdgeS005G009082T q11EdgeS005G009082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G009082TAtanValue.lo = N3.frac (904033525991) (1099511627776) := by simp only [q11EdgeS005G009082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G009082TAtanValue.hi = N3.frac (904033525993) (1099511627776) := by simp only [q11EdgeS005G009082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G009082T.lo = N3.frac (904033525991) (549755813888) := by simp only [q11EdgeS005G009082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G009082T.hi = N3.frac (904033525993) (549755813888) := by simp only [q11EdgeS005G009082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (904033525991 : Int) * (549755813888 : Int) = (904033525991 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G009082TAtanValue.lo) = N3.frac (904033525991) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (904033525991 : Int) * 549755813888 = (904033525991 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G009082TAtanValue.lo) = q11EdgeS005G009082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (904033525993 : Int) * (549755813888 : Int) = (904033525993 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G009082TAtanValue.hi) = N3.frac (904033525993) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (904033525993 : Int) * 549755813888 = (904033525993 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G009082TAtanValue.hi) = q11EdgeS005G009082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
