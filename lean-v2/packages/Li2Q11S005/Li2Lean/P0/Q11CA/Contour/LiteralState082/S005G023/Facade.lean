/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.Edges08_08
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

def q11EdgeS005G023082PE : List EV := [q11EdgeS005G023082P00, q11EdgeS005G023082P01, q11EdgeS005G023082P02, q11EdgeS005G023082P03, q11EdgeS005G023082P04, q11EdgeS005G023082P05, q11EdgeS005G023082P06, q11EdgeS005G023082P07, q11EdgeS005G023082P08]
def q11EdgeS005G023082FE : List EV := [q11EdgeS005G023082F00, q11EdgeS005G023082F01, q11EdgeS005G023082F02, q11EdgeS005G023082F03, q11EdgeS005G023082F04]
theorem q11EdgeS005G023082PE_exact : q11PEdges q11EdgeS005G023082X q11EdgeS005G023082Y = q11EdgeS005G023082PE := by
  change [edge (q11EdgeS005G023082X - pinnedEdge 0) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X - pinnedEdge 1) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X - pinnedEdge 2) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X - pinnedEdge 3) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X - pinnedEdge 4) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X - pinnedEdge 5) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X - pinnedEdge 6) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X - pinnedEdge 7) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X - pinnedEdge 8) q11EdgeS005G023082Y] = q11EdgeS005G023082PE
  rw [q11EdgeS005G023082P00_exact, q11EdgeS005G023082P01_exact, q11EdgeS005G023082P02_exact, q11EdgeS005G023082P03_exact, q11EdgeS005G023082P04_exact, q11EdgeS005G023082P05_exact, q11EdgeS005G023082P06_exact, q11EdgeS005G023082P07_exact, q11EdgeS005G023082P08_exact]
  rfl
theorem q11EdgeS005G023082FE_exact : q11FEdges q11EdgeS005G023082X q11EdgeS005G023082Y = q11EdgeS005G023082FE := by
  change [edge (q11EdgeS005G023082X + frequencyEdge 0) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X + frequencyEdge 1) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X + frequencyEdge 2) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X + frequencyEdge 3) q11EdgeS005G023082Y, edge (q11EdgeS005G023082X + frequencyEdge 4) q11EdgeS005G023082Y] = q11EdgeS005G023082FE
  rw [q11EdgeS005G023082F00_exact, q11EdgeS005G023082F01_exact, q11EdgeS005G023082F02_exact, q11EdgeS005G023082F03_exact, q11EdgeS005G023082F04_exact]
  rfl
def q11EdgeS005G023082W : QI := ⟨((-31757912900449466948506877789775289063208762935251367 : Rat) / 12969589978486266433665761280000000000000000000000000), ((-10585970963399663585970800223525752548048390479037291 : Rat) / 4323196659495422144555253760000000000000000000000000)⟩
def q11EdgeS005G023082D : QI := ⟨((24046486645585584701067522789902228608624596927 : Rat) / 8853906758646624552049159700480000000000000000), ((72139460033336731249502470412330594435811458749 : Rat) / 26561720275939873656147479101440000000000000000)⟩
theorem q11EdgeS005G023082WCore_exact : q11WIcore q11EdgeS005G023082X q11EdgeS005G023082PE q11EdgeS005G023082FE q11EdgeS005G023082E0 q11EdgeS005G023082E2 q11LiteralS005G023082FS48 = q11EdgeS005G023082W := by
  exact q11WICore082_exact q11EdgeS005G023082X q11EdgeS005G023082PE q11EdgeS005G023082FE q11EdgeS005G023082E0 q11EdgeS005G023082E2 q11LiteralS005G023082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G023082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G023082X = (Li2Lean.P0.Q11Data.N3.frac (7945009162782040192841) (32210325147922502045000)) := by unfold q11EdgeS005G023082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G023082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (343728761) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (687457527) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G023082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12929605391) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (25859210823) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G023082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (47932918427) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (47932918435) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G023082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (32135292519) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (64270585041) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G023082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (36420569117) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (72841138237) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G023082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (72271244513) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (18067811129) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G023082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (30883067467) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (30883067469) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G023082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20487823405) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (1280488965) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G023082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9860162191) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (9860162195) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G023082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-15646510593) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-30559591) (536870912))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G023082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (186922222159) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (373844444323) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G023082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1327968966941) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (663984483473) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G023082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2653932752247) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1326966376127) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G023082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4262271802733) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (4262271803189) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G023082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-11719356761) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-23438713517) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G023082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-189349061377) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-378698122749) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G023082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-75305573451) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-9413196679) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G023082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((343728761 : Int) * (1099511627776) - (9860162195) * (549755813888)) * (1099511627776) = (-9172704673) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (343728761) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (9860162195) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-9172704673) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((687457527 : Int) * (1099511627776) - (9860162191) * (1099511627776)) * (137438953472) = (-1146588083) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (687457527) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (9860162191) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1146588083) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-9172704673) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-1146588083) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((-11719356761 : Int) * (1099511627776) - (-378698122749) * (274877906944)) * (1099511627776) = (331820695705) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (-11719356761) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-378698122749) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (331820695705) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((-23438713517 : Int) * (549755813888) - (-189349061377) * (549755813888)) * (137438953472) = (41477586965) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (-23438713517) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-189349061377) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (41477586965) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082E0.g q11EdgeS005G023082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (331820695705) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (41477586965) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((-9172704673 : Int) * (1099511627776) + (331820695705) * (1099511627776)) * (137438953472) = (40330998879) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (-9172704673) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (331820695705) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (40330998879) (137438953472)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((-1146588083 : Int) * (137438953472) + (41477586965) * (137438953472)) * (68719476736) = (20165499441) * (137438953472) * (137438953472) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (-1146588083) (137438953472)) + (Li2Lean.P0.Q11Data.N3.frac (41477586965) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (20165499441) (68719476736)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082E0.g q11EdgeS005G023082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (40330998879) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (20165499441) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (16887486951153992752168960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((7945009162782040192841 : Int) * (1257187716482548928405104471)) * (16887486951153992752168960000000000000000000000000) = (9988367926790880973527186067843309105069591292111) * (32210325147922502045000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (7945009162782040192841) (32210325147922502045000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (9988367926790880973527186067843309105069591292111) (16887486951153992752168960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (2110935868894249094021120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((7945009162782040192841 : Int) * (157148464642155793327314923)) * (2110935868894249094021120000000000000000000000000) = (1248545991499057245010314114765983229415657066243) * (32210325147922502045000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (7945009162782040192841) (32210325147922502045000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1248545991499057245010314114765983229415657066243) (2110935868894249094021120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (32210325147922502045000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (32210325147922502045000) ≤ (7945009162782040192841) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7945009162782040192841) (32210325147922502045000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9988367926790880973527186067843309105069591292111) (16887486951153992752168960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1248545991499057245010314114765983229415657066243) (2110935868894249094021120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((-15646510593 : Int) * (549755813888) - (-23438713517) * (274877906944)) * (549755813888) = (-7854307669) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (-15646510593) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-23438713517) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-7854307669) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (536870912 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((-30559591 : Int) * (274877906944) - (-11719356761) * (536870912)) * (274877906944) = (-3927153831) * (536870912) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (-30559591) (536870912)) - (Li2Lean.P0.Q11Data.N3.frac (-11719356761) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (-3927153831) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-7854307669) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-3927153831) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (16887486951153992752168960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (16887486951153992752168960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((9988367926790880973527186067843309105069591292111 : Int) * (549755813888) + (-7854307669) * (16887486951153992752168960000000000000000000000000)) * (16887486951153992752168960000000000000000000000000) = (9747098048565257587878733611268869102628185042111) * (16887486951153992752168960000000000000000000000000) * (549755813888) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (9988367926790880973527186067843309105069591292111) (16887486951153992752168960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-7854307669) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (9747098048565257587878733611268869102628185042111) (16887486951153992752168960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (2110935868894249094021120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (2110935868894249094021120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1248545991499057245010314114765983229415657066243 : Int) * (274877906944) + (-3927153831) * (2110935868894249094021120000000000000000000000000)) * (2110935868894249094021120000000000000000000000000) = (1218387256747732711643842088800531035201789878743) * (2110935868894249094021120000000000000000000000000) * (274877906944) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1248545991499057245010314114765983229415657066243) (2110935868894249094021120000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-3927153831) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1218387256747732711643842088800531035201789878743) (2110935868894249094021120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (9747098048565257587878733611268869102628185042111) (16887486951153992752168960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1218387256747732711643842088800531035201789878743) (2110935868894249094021120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (16887486951153992752168960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (16887486951153992752168960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((9747098048565257587878733611268869102628185042111 : Int) * (2000000000000000000000) + (1693147180559945309417) * (16887486951153992752168960000000000000000000000000)) * (16887486951153992752168960000000000000000000000000) = (24043598507609882427986126583449380955159733202111) * (16887486951153992752168960000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (9747098048565257587878733611268869102628185042111) (16887486951153992752168960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (24043598507609882427986126583449380955159733202111) (16887486951153992752168960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (2110935868894249094021120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (2110935868894249094021120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((1218387256747732711643842088800531035201789878743 : Int) * (1000000000000000000000) + (846573590279972654709) * (2110935868894249094021120000000000000000000000000)) * (2110935868894249094021120000000000000000000000000) = (3005449814128310816658321678257542141315243958743) * (2110935868894249094021120000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (1218387256747732711643842088800531035201789878743) (2110935868894249094021120000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3005449814128310816658321678257542141315243958743) (2110935868894249094021120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (24043598507609882427986126583449380955159733202111) (16887486951153992752168960000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3005449814128310816658321678257542141315243958743) (2110935868894249094021120000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((343728761 : Int) * (1099511627776) - (25859210823) * (549755813888)) * (1099511627776) = (-25171753301) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (343728761) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (25859210823) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-25171753301) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((687457527 : Int) * (549755813888) - (12929605391) * (1099511627776)) * (1099511627776) = (-25171753255) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (687457527) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (12929605391) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-25171753255) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-25171753301) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-25171753255) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (-25171753301)) * (103079215104000000000000) = (-176202273107) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-25171753301) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (-25171753255)) * (20615843020800000000000) = (-35240454557) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (-25171753255) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0221 : ((12929605391 : Int) * (1099511627776) - (47932918435) * (549755813888)) * (1099511627776) = (-22073707653) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (12929605391) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (47932918435) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-22073707653) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((25859210823 : Int) * (1099511627776) - (47932918427) * (1099511627776)) * (274877906944) = (-5518426901) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (25859210823) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (47932918427) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-5518426901) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-22073707653) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-5518426901) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (-22073707653)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-22073707653) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (-5518426901)) * (1) = (0) * (1) * (274877906944) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (-5518426901) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0272 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0273 : ((47932918427 : Int) * (1099511627776) - (64270585041) * (1099511627776)) * (549755813888) = (-8168833307) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (47932918427) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (64270585041) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-8168833307) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((47932918435 : Int) * (549755813888) - (32135292519) * (1099511627776)) * (1099511627776) = (-16337666603) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (47932918435) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (32135292519) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-16337666603) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8168833307) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (-16337666603) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (-8168833307)) * (8246337208320000000000) = (-35192201849601368671) * (15000000000) * (549755813888) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-8168833307) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-35192201849601368671) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (-16337666603)) * (16492674416640000000000) = (-70384403651813568559) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-16337666603) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-70384403651813568559) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-35192201849601368671) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (-70384403651813568559) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((32135292519 : Int) * (1099511627776) - (72841138237) * (549755813888)) * (1099511627776) = (-8570553199) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (32135292519) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (72841138237) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-8570553199) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((64270585041 : Int) * (549755813888) - (36420569117) * (1099511627776)) * (1099511627776) = (-8570553193) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (64270585041) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (36420569117) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (-8570553193) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-8570553199) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-8570553193) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (-8570553199)) * (412316860416000000000000) = (-1773582861435812308271) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-8570553199) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1773582861435812308271) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (-8570553193)) * (412316860416000000000000) = (-1773582860194177501097) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (-8570553193) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (-1773582860194177501097) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1773582861435812308271) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1773582860194177501097) (412316860416000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0375 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((36420569117 : Int) * (274877906944) - (18067811129) * (549755813888)) * (549755813888) = (284946859) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (36420569117) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (18067811129) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (284946859) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((72841138237 : Int) * (1099511627776) - (72271244513) * (1099511627776)) * (274877906944) = (142473431) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (72841138237) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (72271244513) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (142473431) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (284946859) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (142473431) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (284946859)) * (4123168604160000000000) = (1486591652492817983) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (284946859) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1486591652492817983) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (142473431)) * (2061584302080000000000) = (743295834072034747) * (7500000000) * (274877906944) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (142473431) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (743295834072034747) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1486591652492817983) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (743295834072034747) (2061584302080000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((72271244513 : Int) * (549755813888) - (30883067469) * (1099511627776)) * (1099511627776) = (10505109575) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (72271244513) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (30883067469) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (10505109575) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((18067811129 : Int) * (549755813888) - (30883067467) * (274877906944)) * (549755813888) = (5252554791) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (18067811129) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (30883067467) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5252554791) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10505109575) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (5252554791) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (10505109575)) * (4123168604160000000000) = (33790610040963010373) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10505109575) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (33790610040963010373) (4123168604160000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (5252554791)) * (17179869184000000000000) = (140794208597829695007) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (5252554791) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (140794208597829695007) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (33790610040963010373) (4123168604160000000000)), (Li2Lean.P0.Q11Data.N3.frac (140794208597829695007) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0478 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0479 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0480 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0481 : ((30883067467 : Int) * (34359738368) - (1280488965) * (549755813888)) * (549755813888) = (10395244027) * (549755813888) * (34359738368) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (30883067467) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1280488965) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (10395244027) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((30883067469 : Int) * (549755813888) - (20487823405) * (549755813888)) * (17179869184) = (324851377) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (30883067469) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (20487823405) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (324851377) (17179869184)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (10395244027) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (324851377) (17179869184))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (10395244027)) * (51539607552000000000000) = (974554127520854755973) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10395244027) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (974554127520854755973) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (17179869184 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (324851377)) * (1610612736000000000000) = (30454816593425148623) * (93750000000) * (17179869184) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (324851377) (17179869184)) = (Li2Lean.P0.Q11Data.N3.frac (30454816593425148623) (1610612736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (974554127520854755973) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (30454816593425148623) (1610612736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((20487823405 : Int) * (1099511627776) - (9860162195) * (549755813888)) * (1099511627776) = (31115484615) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (20487823405) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (9860162195) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (31115484615) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((1280488965 : Int) * (1099511627776) - (9860162191) * (34359738368)) * (1099511627776) = (31115484689) * (34359738368) * (1099511627776) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (1280488965) (34359738368)) - (Li2Lean.P0.Q11Data.N3.frac (9860162191) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (31115484689) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31115484615) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (31115484689) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (31115484615)) * (6871947673600000000000) = (194471778841675634359) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (31115484615) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (194471778841675634359) (6871947673600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (31115484689)) * (103079215104000000000000) = (2917076689562634515311) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (31115484689) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2917076689562634515311) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (194471778841675634359) (6871947673600000000000)), (Li2Lean.P0.Q11Data.N3.frac (2917076689562634515311) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0575 : (536870912 : Int) ≠ 0 := by decide +kernel
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((186922222159 : Int) * (536870912) - (-30559591) * (549755813888)) * (549755813888) = (218215243343) * (549755813888) * (536870912) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (186922222159) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-30559591) (536870912)) = (Li2Lean.P0.Q11Data.N3.frac (218215243343) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((373844444323 : Int) * (274877906944) - (-15646510593) * (1099511627776)) * (1099511627776) = (436430486695) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (373844444323) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-15646510593) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (436430486695) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (218215243343) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (436430486695) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (218215243343)) * (103079215104000000000000) = (31839598663676112504313) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (218215243343) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (31839598663676112504313) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (436430486695)) * (41231686041600000000000) = (12735839465733081455149) * (187500000000) * (1099511627776) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (436430486695) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12735839465733081455149) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31839598663676112504313) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (12735839465733081455149) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((1327968966941 : Int) * (1099511627776) - (373844444323) * (1099511627776)) * (549755813888) = (477062261309) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (1327968966941) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (373844444323) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (477062261309) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((663984483473 : Int) * (549755813888) - (186922222159) * (549755813888)) * (274877906944) = (238531130657) * (549755813888) * (549755813888) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (663984483473) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (186922222159) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (238531130657) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (477062261309) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (238531130657) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (477062261309)) * (164926744166400000000000) = (31108212763329691723529) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (477062261309) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (31108212763329691723529) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (238531130657)) * (82463372083200000000000) = (15554106381827865530717) * (300000000000) * (274877906944) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (238531130657) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (15554106381827865530717) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31108212763329691723529) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (15554106381827865530717) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((2653932752247 : Int) * (549755813888) - (663984483473) * (1099511627776)) * (1099511627776) = (1325963785301) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (2653932752247) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (663984483473) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1325963785301) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((1326966376127 : Int) * (1099511627776) - (1327968966941) * (549755813888)) * (1099511627776) = (1325963785313) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (1326966376127) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (1327968966941) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1325963785313) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F03.g q11EdgeS005G023082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1325963785301) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1325963785313) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1325963785301)) * (549755813888000000000000) = (2955810079982382120289) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1325963785301) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2955810079982382120289) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (1325963785313)) * (549755813888000000000000) = (2955810080009132263357) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1325963785313) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (2955810080009132263357) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F03.g q11EdgeS005G023082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2955810079982382120289) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2955810080009132263357) (549755813888000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0709 : ((4262271802733 : Int) * (549755813888) - (1326966376127) * (1099511627776)) * (1099511627776) = (1608339050479) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (4262271802733) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1326966376127) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1608339050479) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((4262271803189 : Int) * (1099511627776) - (2653932752247) * (1099511627776)) * (549755813888) = (804169525471) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (4262271803189) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2653932752247) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (804169525471) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F04.g q11EdgeS005G023082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1608339050479) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (804169525471) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1608339050479)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1608339050479) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (804169525471)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (804169525471) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F04.g q11EdgeS005G023082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (2110935868894249094021120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (2110935868894249094021120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((40330998879 : Int) * (2110935868894249094021120000000000000000000000000) - (3005449814128310816658321678257542141315243958743) * (137438953472)) * (2110935868894249094021120000000000000000000000000) = (-2386002779562820123014861305544929989215634583743) * (137438953472) * (2110935868894249094021120000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (40330998879) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (3005449814128310816658321678257542141315243958743) (2110935868894249094021120000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2386002779562820123014861305544929989215634583743) (2110935868894249094021120000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (16887486951153992752168960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (16887486951153992752168960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((20165499441 : Int) * (16887486951153992752168960000000000000000000000000) - (24043598507609882427986126583449380955159733202111) * (68719476736)) * (16887486951153992752168960000000000000000000000000) = (-19088022230717338961038427175147073826253483202111) * (68719476736) * (16887486951153992752168960000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (20165499441) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (24043598507609882427986126583449380955159733202111) (16887486951153992752168960000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-19088022230717338961038427175147073826253483202111) (16887486951153992752168960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082E0.g q11EdgeS005G023082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2386002779562820123014861305544929989215634583743) (2110935868894249094021120000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-19088022230717338961038427175147073826253483202111) (16887486951153992752168960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (103079215104000000000000) + (-176202273107) * (1)) * (103079215104000000000000) = (-176202273107) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (20615843020800000000000) + (-35240454557) * (1)) * (20615843020800000000000) = (-35240454557) * (1) * (20615843020800000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((-176202273107 : Int) * (1) + (0) * (103079215104000000000000)) * (103079215104000000000000) = (-176202273107) * (103079215104000000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((-35240454557 : Int) * (1) + (0) * (20615843020800000000000)) * (20615843020800000000000) = (-35240454557) * (20615843020800000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((-176202273107 : Int) * (8246337208320000000000) + (-35192201849601368671) * (103079215104000000000000)) * (206158430208000000000000) = (-879805046592438762989) * (103079215104000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (-176202273107) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-35192201849601368671) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-879805046592438762989) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((-35240454557 : Int) * (16492674416640000000000) + (-70384403651813568559) * (20615843020800000000000)) * (82463372083200000000000) = (-351922018400029661023) * (20615843020800000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (-35240454557) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-70384403651813568559) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-351922018400029661023) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-879805046592438762989) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-351922018400029661023) (82463372083200000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((-879805046592438762989 : Int) * (412316860416000000000000) + (-1773582861435812308271) * (206158430208000000000000)) * (137438953472000000000000) = (-1177730984873563278083) * (206158430208000000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (-879805046592438762989) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1773582861435812308271) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1177730984873563278083) (137438953472000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((-351922018400029661023 : Int) * (412316860416000000000000) + (-1773582860194177501097) * (82463372083200000000000)) * (103079215104000000000000) = (-883298238048581451553) * (82463372083200000000000) * (412316860416000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (-351922018400029661023) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (-1773582860194177501097) (412316860416000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-883298238048581451553) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1177730984873563278083) (137438953472000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-883298238048581451553) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (137438953472000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((-1177730984873563278083 : Int) * (4123168604160000000000) + (1486591652492817983) * (137438953472000000000000)) * (412316860416000000000000) = (-3384533789371408035949) * (137438953472000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (-1177730984873563278083) (137438953472000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1486591652492817983) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-3384533789371408035949) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((-883298238048581451553 : Int) * (2061584302080000000000) + (743295834072034747) * (103079215104000000000000)) * (103079215104000000000000) = (-846133446344979714203) * (103079215104000000000000) * (2061584302080000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (-883298238048581451553) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (743295834072034747) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-846133446344979714203) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3384533789371408035949) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-846133446344979714203) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (4123168604160000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((-3384533789371408035949 : Int) * (4123168604160000000000) + (33790610040963010373) * (412316860416000000000000)) * (412316860416000000000000) = (-5472785275106998649) * (412316860416000000000000) * (4123168604160000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (-3384533789371408035949) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (33790610040963010373) (4123168604160000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-5472785275106998649) (412316860416000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((-846133446344979714203 : Int) * (17179869184000000000000) + (140794208597829695007) * (103079215104000000000000)) * (103079215104000000000000) = (-1368194758001544161) * (103079215104000000000000) * (17179869184000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (-846133446344979714203) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (140794208597829695007) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1368194758001544161) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5472785275106998649) (412316860416000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1368194758001544161) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (412316860416000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((-5472785275106998649 : Int) * (51539607552000000000000) + (974554127520854755973) * (412316860416000000000000)) * (82463372083200000000000) = (1558192046978346209827) * (412316860416000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (-5472785275106998649) (412316860416000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (974554127520854755973) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1558192046978346209827) (82463372083200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (1610612736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((-1368194758001544161 : Int) * (1610612736000000000000) + (30454816593425148623) * (103079215104000000000000)) * (34359738368000000000000) = (649246689073735989237) * (103079215104000000000000) * (1610612736000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (-1368194758001544161) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (30454816593425148623) (1610612736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (649246689073735989237) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1558192046978346209827) (82463372083200000000000)), (Li2Lean.P0.Q11Data.N3.frac (649246689073735989237) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (6871947673600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((1558192046978346209827 : Int) * (6871947673600000000000) + (194471778841675634359) * (82463372083200000000000)) * (16492674416640000000000) = (778370678615690764427) * (82463372083200000000000) * (6871947673600000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (1558192046978346209827) (82463372083200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (194471778841675634359) (6871947673600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (778370678615690764427) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((649246689073735989237 : Int) * (103079215104000000000000) + (2917076689562634515311) * (34359738368000000000000)) * (51539607552000000000000) = (2432408378391921241511) * (34359738368000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (649246689073735989237) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2917076689562634515311) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2432408378391921241511) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (778370678615690764427) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (2432408378391921241511) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (778370678615690764427)) * (8246337208320000000000) = (778370678615690764427) * (1) * (16492674416640000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (778370678615690764427) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (778370678615690764427) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (2432408378391921241511)) * (25769803776000000000000) = (2432408378391921241511) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (2432408378391921241511) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2432408378391921241511) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (778370678615690764427) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (2432408378391921241511) (25769803776000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (2110935868894249094021120000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (202649843413847913026027520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-2386002779562820123014861305544929989215634583743 : Int) * (25769803776000000000000) - (2432408378391921241511) * (2110935868894249094021120000000000000000000000000)) * (202649843413847913026027520000000000000000000000000) = (-248184358820583147310019191370860602302102043086203) * (2110935868894249094021120000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-2386002779562820123014861305544929989215634583743) (2110935868894249094021120000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (2432408378391921241511) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-248184358820583147310019191370860602302102043086203) (202649843413847913026027520000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (16887486951153992752168960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (1621198747310783304208220160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-19088022230717338961038427175147073826253483202111 : Int) * (8246337208320000000000) - (778370678615690764427) * (16887486951153992752168960000000000000000000000000)) * (1621198747310783304208220160000000000000000000000000) = (-1985474869523745447980573186335118359495718908887031) * (16887486951153992752168960000000000000000000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-19088022230717338961038427175147073826253483202111) (16887486951153992752168960000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (778370678615690764427) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1985474869523745447980573186335118359495718908887031) (1621198747310783304208220160000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082E0.g q11EdgeS005G023082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-248184358820583147310019191370860602302102043086203) (202649843413847913026027520000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-1985474869523745447980573186335118359495718908887031) (1621198747310783304208220160000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (31839598663676112504313) * (1)) * (103079215104000000000000) = (31839598663676112504313) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (31839598663676112504313) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (31839598663676112504313) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (41231686041600000000000) + (12735839465733081455149) * (1)) * (41231686041600000000000) = (12735839465733081455149) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (12735839465733081455149) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12735839465733081455149) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (31839598663676112504313) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (12735839465733081455149) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((31839598663676112504313 : Int) * (164926744166400000000000) + (31108212763329691723529) * (103079215104000000000000)) * (274877906944000000000000) = (136752617708685786217383) * (103079215104000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (31839598663676112504313) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (31108212763329691723529) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (136752617708685786217383) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (82463372083200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((12735839465733081455149 : Int) * (82463372083200000000000) + (15554106381827865530717) * (41231686041600000000000)) * (16492674416640000000000) = (8205157062658805688203) * (41231686041600000000000) * (82463372083200000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (12735839465733081455149) (41231686041600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (15554106381827865530717) (82463372083200000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8205157062658805688203) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (136752617708685786217383) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (8205157062658805688203) (16492674416640000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((136752617708685786217383 : Int) * (549755813888000000000000) + (2955810079982382120289) * (274877906944000000000000)) * (109951162777600000000000) = (55292209099470790911011) * (274877906944000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (136752617708685786217383) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2955810079982382120289) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (55292209099470790911011) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((8205157062658805688203 : Int) * (549755813888000000000000) + (2955810080009132263357) * (16492674416640000000000)) * (1649267441664000000000000) = (829383136505907965610371) * (16492674416640000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (8205157062658805688203) (16492674416640000000000)) + (Li2Lean.P0.Q11Data.N3.frac (2955810080009132263357) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (829383136505907965610371) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F03.g q11EdgeS005G023082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (55292209099470790911011) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (829383136505907965610371) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((55292209099470790911011 : Int) * (1) + (0) * (109951162777600000000000)) * (109951162777600000000000) = (55292209099470790911011) * (109951162777600000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (55292209099470790911011) (109951162777600000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (55292209099470790911011) (109951162777600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((829383136505907965610371 : Int) * (1) + (0) * (1649267441664000000000000)) * (1649267441664000000000000) = (829383136505907965610371) * (1649267441664000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (829383136505907965610371) (1649267441664000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (829383136505907965610371) (1649267441664000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F03.g q11EdgeS005G023082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F04.g q11EdgeS005G023082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (55292209099470790911011) (109951162777600000000000)), (Li2Lean.P0.Q11Data.N3.frac (829383136505907965610371) (1649267441664000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (202649843413847913026027520000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (1649267441664000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (12969589978486266433665761280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-248184358820583147310019191370860602302102043086203 : Int) * (1649267441664000000000000) - (829383136505907965610371) * (202649843413847913026027520000000000000000000000000)) * (12969589978486266433665761280000000000000000000000000) = (-22405942641045419254570368501191351477195051997751367) * (202649843413847913026027520000000000000000000000000) * (1649267441664000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-248184358820583147310019191370860602302102043086203) (202649843413847913026027520000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (829383136505907965610371) (1649267441664000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-22405942641045419254570368501191351477195051997751367) (12969589978486266433665761280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (1621198747310783304208220160000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (109951162777600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (12969589978486266433665761280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-1985474869523745447980573186335118359495718908887031 : Int) * (109951162777600000000000) - (55292209099470790911011) * (1621198747310783304208220160000000000000000000000000)) * (12969589978486266433665761280000000000000000000000000) = (-22405942632609177756841702429865976394462437062111873) * (1621198747310783304208220160000000000000000000000000) * (109951162777600000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-1985474869523745447980573186335118359495718908887031) (1621198747310783304208220160000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (55292209099470790911011) (109951162777600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-22405942632609177756841702429865976394462437062111873) (12969589978486266433665761280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082E0.g q11EdgeS005G023082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F03.g q11EdgeS005G023082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F04.g q11EdgeS005G023082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-22405942641045419254570368501191351477195051997751367) (12969589978486266433665761280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-22405942632609177756841702429865976394462437062111873) (12969589978486266433665761280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (34359738368) - (-9413196679) * (51539607552000000000000)) * (51539607552000000000000) = (18581808588925458314171) * (51539607552000000000000) * (34359738368) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-9413196679) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (18581808588925458314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (274877906944) - (-75305573451) * (103079215104000000000000)) * (103079215104000000000000) = (37163617185060469454039) * (103079215104000000000000) * (274877906944) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-75305573451) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (37163617185060469454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G023082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18581808588925458314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (37163617185060469454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (18581808588925458314171)) * (25769803776000000000000) = (18581808588925458314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (18581808588925458314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (18581808588925458314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (37163617185060469454039)) * (51539607552000000000000) = (37163617185060469454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (37163617185060469454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (37163617185060469454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G023082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18581808588925458314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (37163617185060469454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (12969589978486266433665761280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (12969589978486266433665761280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-22405942641045419254570368501191351477195051997751367 : Int) * (51539607552000000000000) - (37163617185060469454039) * (12969589978486266433665761280000000000000000000000000)) * (12969589978486266433665761280000000000000000000000000) = (-31757912900449466948506877789775289063208762935251367) * (12969589978486266433665761280000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-22405942641045419254570368501191351477195051997751367) (12969589978486266433665761280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (37163617185060469454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-31757912900449466948506877789775289063208762935251367) (12969589978486266433665761280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (12969589978486266433665761280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (4323196659495422144555253760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-22405942632609177756841702429865976394462437062111873 : Int) * (25769803776000000000000) - (18581808588925458314171) * (12969589978486266433665761280000000000000000000000000)) * (4323196659495422144555253760000000000000000000000000) = (-10585970963399663585970800223525752548048390479037291) * (12969589978486266433665761280000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-22405942632609177756841702429865976394462437062111873) (12969589978486266433665761280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (18581808588925458314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-10585970963399663585970800223525752548048390479037291) (4323196659495422144555253760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082E0.g q11EdgeS005G023082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F03.g q11EdgeS005G023082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F04.g q11EdgeS005G023082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G023082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-31757912900449466948506877789775289063208762935251367) (12969589978486266433665761280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-10585970963399663585970800223525752548048390479037291) (4323196659495422144555253760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G023082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-31757912900449466948506877789775289063208762935251367) (12969589978486266433665761280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-10585970963399663585970800223525752548048390479037291) (4323196659495422144555253760000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G023082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082E0.g q11EdgeS005G023082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F03.g q11EdgeS005G023082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F04.g q11EdgeS005G023082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G023082FS48.v))) q11EdgeS005G023082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082E0.g q11EdgeS005G023082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G023082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F00.g q11EdgeS005G023082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P00.g q11EdgeS005G023082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P01.g q11EdgeS005G023082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P02.g q11EdgeS005G023082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P03.g q11EdgeS005G023082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P04.g q11EdgeS005G023082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P05.g q11EdgeS005G023082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P06.g q11EdgeS005G023082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082P07.g q11EdgeS005G023082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F01.g q11EdgeS005G023082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F02.g q11EdgeS005G023082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F03.g q11EdgeS005G023082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G023082F04.g q11EdgeS005G023082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G023082FS48.v))) = q11EdgeS005G023082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G023082DCore_exact : q11DIcore q11EdgeS005G023082Xp q11EdgeS005G023082Yp q11EdgeS005G023082PE q11EdgeS005G023082FE q11EdgeS005G023082E0 q11EdgeS005G023082E2 q11LiteralS005G023082FS48 = q11EdgeS005G023082D := by
  refine q11DICore082_exact q11EdgeS005G023082Xp q11EdgeS005G023082Yp q11EdgeS005G023082PE q11EdgeS005G023082FE q11EdgeS005G023082E0 q11EdgeS005G023082E2 q11LiteralS005G023082FS48 q11EdgeGlobals082L11 q11EdgeS005G023082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G023082Xp = N3.frac (-5964096312109800000) (6442065029584500409) := by simp only [q11EdgeS005G023082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G023082Yp = N3.frac (-1017232891774850593661) (1288413005916900081800) := by simp only [q11EdgeS005G023082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G023082FS48.c0 = N3.frac (260642165418557640993729779475928382827886421737151316216572925192187726322246505931550801646106153939501580210972964988150032177319513233709871795768293463924331827374669164723843803221275680589597511148778479120869580664622489648683123773041515215731242765006286510422044078782005733799402127947103538684008357454559622385309854010776615412401895590158591311436863530098796224794635817539970417577025303750160436249215120270719766312965655498702544230305335277272552196678925039355369507360959135884340098031753316820000459313358262305053236126101854276443052027909423789121473039055096794138514202733794536961364439067746630960383592939407607545128454338506405873875802531444227724534883325537027680363969995425360522996016464296455096390477420214907715434257903947787185922962604929143037386040723229211744094452088763321259484676093568872250658009109687827472569044996425038304344157289877111381121) (681090803325566248525113081865705411052618222456430588250594370992875245797628049998238262827908618657825449326520871259876893601911633785967219729381460103464288385915622768206272731503914122427851968770295465785442863137706758621728980498256974047899072033913027432093299306440213104409070470638904495071883371448094883438793384763570571683792801453126532451338407869168143601542889078645536287641704883305263514478512076329787104610958211535655440853579657237191539818142546629649964357752523952280831235852812716166902008952387728543063373326326075395766819086586242872631573829835110857320463240264710322419422359508163698973129802314532670822936818912823926828993203690022990302233806369746816400555789513384741453964852529381605452802885921018459690490026648760322054983291901641421370124148933921884804840372723046853786623705605281505388045847198052295201858493323850888427096157289877111381121) := by simp only [q11LiteralS005G023082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G023082FS48.c1 = N3.frac (1778049457713339361820693623724007673419369331344163802503400943474461002191651441039003261583585048989936188338751766979656282673546134518225679800111942192803595565559070867702906055016988574500478285357042564652196743422475898690663794338392371268618972037890102791062773451862671274673434648560765790760328968382703151253989919929990672197262413445167224191188598523967730671076738062956695283496017114244493934014725868562513130327938582159270646714041961769825741369739138961228343080856060379738119049687312018141977169975141541321518020823000081457978812458535768182343274263125512555383287950606168930757995914953752534820154835796359563277703467837031475050694733462765411433154902469667007227761034061742200638604618045103177686037810544562408337302920745997357833202368705527723464337625842881845226742290309601243205703134701933855119946839186416206144122332521872342030655721351837026588923011920487220621511) (4387631246075245084356285845376999146079897225608482440281688949350036633451112189297803351027223471365636328512715713163824330916463173160801130288763206325902346708769948458279433969563950352641274733263876102871360412699490780724105128520109113357715407989322409242348542131735204489994919482873719327971744877053843452286592507582721472878500619772667528537409054125065577213287154602040991703077061036830282168000881614943767907955618326242261162640922542615510995606335384414913954025505955283414980262428698130321246855541977048591605966696298131180044041412457500827019028343238854300134683584853466478877663904288881243838349431056881426649343424934677755895216501346703462647065291647162102954847927200233537140684882228873146458425414326309392252767595932898370899806587522972562911005843797784711351682910688945722143618131626620018216187859342698829231090166197084806854691584638051825554118988079512779378489) := by simp only [q11LiteralS005G023082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G023082FS48.s0 = N3.frac (-629245853367815527438248629993022517835827729122005315475067608347888820593224638400783244763358797415303892105031503687169359286721422944760602876408995247866020117474694320639826112629527212234216137024676910195302351538359517173474603423153366558182309397169663874121260441982458838082342556872247232323239755174362016021584957487554841268176464032092152083157177317820266956412675944558402405025000131311451919633812566783991381419846696355873197006578502176718822691061552459762844465955636164917755309713274194707124731019201044663012945280125317251436349248160194865608045750253976676786230595419469090866183461131171260346576041899085338865757335038783725755068104325641467612423455151334924937276636193332021868590672836739865620924325561261431678186186251420087389099732532513337328415379077384846897482553091307359241814266581012961197021828701086270461841942758591546456531797674272000000000) (681090803325566248525113081865705411052618222456430588250594370992875245797628049998238262827908618657825449326520871259876893601911633785967219729381460103464288385915622768206272731503914122427851968770295465785442863137706758621728980498256974047899072033913027432093299306440213104409070470638904495071883371448094883438793384763570571683792801453126532451338407869168143601542889078645536287641704883305263514478512076329787104610958211535655440853579657237191539818142546629649964357752523952280831235852812716166902008952387728543063373326326075395766819086586242872631573829835110857320463240264710322419422359508163698973129802314532670822936818912823926828993203690022990302233806369746816400555789513384741453964852529381605452802885921018459690490026648760322054983291901641421370124148933921884804840372723046853786623705605281505388045847198052295201858493323850888427096157289877111381121) := by simp only [q11LiteralS005G023082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G023082FS48.s1 = N3.frac (4011215286850246798040966411162322500188343978931304798793813134937184043787002567648757213873493126527327198773621725516054377227825128043729087669123586395949704030976325123745761069658830957178643005249166250599472679922476933643595857800365502515342546963572106841400416759708242502186682038931454013727377044719779358178481735172306228875099375557581020970538402892000331978734434738183378189952628851565820572770591788159683220976238760481199324550854356606051578002819045626267223133662503588418584800505595496487127324250787458169856720253604543824227641254309572134374349475385386054441110569671248772508129022101512721053159482863336164776841774713125560671822041226156207724687289297291027178988730181614518464991484946018744729123612017566314048850703762673402096118254225420733098376214341163571350179852636771816054903050136255605004966323277618120692767454084631293628431087627449281543838675126774000000000) (4387631246075245084356285845376999146079897225608482440281688949350036633451112189297803351027223471365636328512715713163824330916463173160801130288763206325902346708769948458279433969563950352641274733263876102871360412699490780724105128520109113357715407989322409242348542131735204489994919482873719327971744877053843452286592507582721472878500619772667528537409054125065577213287154602040991703077061036830282168000881614943767907955618326242261162640922542615510995606335384414913954025505955283414980262428698130321246855541977048591605966696298131180044041412457500827019028343238854300134683584853466478877663904288881243838349431056881426649343424934677755895216501346703462647065291647162102954847927200233537140684882228873146458425414326309392252767595932898370899806587522972562911005843797784711351682910688945722143618131626620018216187859342698829231090166197084806854691584638051825554118988079512779378489) := by simp only [q11LiteralS005G023082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G023082FS48.v.lo = N3.frac (-75305573451) (274877906944) := by simp only [q11LiteralS005G023082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G023082FS48.v.hi = N3.frac (-9413196679) (34359738368) := by simp only [q11LiteralS005G023082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G023082FS48.d.lo = N3.frac (64285383659) (549755813888) := by simp only [q11LiteralS005G023082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G023082FS48.d.hi = N3.frac (32142692041) (274877906944) := by simp only [q11LiteralS005G023082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G023082P00.g.lo = N3.frac (343728761) (549755813888) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G023082P00.g.hi = N3.frac (687457527) (1099511627776) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G023082P00.l.lo = N3.frac (-411678976161) (2199023255552) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G023082P00.l.hi = N3.frac (-25729935925) (137438953472) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G023082P00.a.lo = N3.frac (-1107005763) (274877906944) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G023082P00.a.hi = N3.frac (-2214011525) (549755813888) := by simp only [q11EdgeS005G023082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G023082PE.getD 0 dflt).g.lo = q11EdgeS005G023082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G023082PE.getD 0 dflt).g.lo = N3.frac (343728761) (549755813888) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G023082PE.getD 0 dflt).g.hi = q11EdgeS005G023082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G023082PE.getD 0 dflt).g.hi = N3.frac (687457527) (1099511627776) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G023082PE.getD 0 dflt).l.lo = q11EdgeS005G023082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G023082PE.getD 0 dflt).l.lo = N3.frac (-411678976161) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G023082PE.getD 0 dflt).l.hi = q11EdgeS005G023082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G023082PE.getD 0 dflt).l.hi = N3.frac (-25729935925) (137438953472) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G023082PE.getD 0 dflt).a.lo = q11EdgeS005G023082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G023082PE.getD 0 dflt).a.lo = N3.frac (-1107005763) (274877906944) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G023082PE.getD 0 dflt).a.hi = q11EdgeS005G023082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G023082PE.getD 0 dflt).a.hi = N3.frac (-2214011525) (549755813888) := hBridge33.trans hBridge22
  have hInt35 : 0 < (6442065029584500409 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-5964096312109800000 : Int) * 1 < (0 : Int) * 6442065029584500409 := by decide +kernel
  have hBridge38 : q11EdgeS005G023082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-5964096312109800000 : Int) * (-25729935925 : Int) * (13834229310385350862576812032 : Int) = (2397747124392405555696328125 : Int) * 6442065029584500409 * 137438953472 := by decide +kernel
  have hBridge43 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) = N3.frac (2397747124392405555696328125) (13834229310385350862576812032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-5964096312109800000 : Int) * (-411678976161 : Int) * (221347668966165613801228992512 : Int) = (38363954117108724528351215625 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) = N3.frac (38363954117108724528351215625) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (1288413005916900081800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-1017232891774850593661 : Int) * 1 < (0 : Int) * 1288413005916900081800 := by decide +kernel
  have hBridge52 : q11EdgeS005G023082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (28332501627669198566557311041536 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-1017232891774850593661 : Int) * (-2214011525 : Int) * (28332501627669198566557311041536 : Int) = (90086613839943876780741837721 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge57 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi) = N3.frac (90086613839943876780741837721) (28332501627669198566557311041536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (3979283936470393057100745932800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-1017232891774850593661 : Int) * (-1107005763 : Int) * (3979283936470393057100745932800 : Int) = (12652614309077695569064025487 : Int) * 1288413005916900081800 * 274877906944 := by decide +kernel
  have hBridge62 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo) = N3.frac (12652614309077695569064025487) (3979283936470393057100745932800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (28332501627669198566557311041536 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (28332501627669198566557311041536 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((2397747124392405555696328125 : Int) * 28332501627669198566557311041536 + (90086613839943876780741837721 : Int) * 13834229310385350862576812032) * (28332501627669198566557311041536 : Int) = (5000672724595590454846821837721 : Int) * 13834229310385350862576812032 * 28332501627669198566557311041536 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) = N3.frac (5000672724595590454846821837721) (28332501627669198566557311041536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (3979283936470393057100745932800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((38363954117108724528351215625 : Int) * 3979283936470393057100745932800 + (12652614309077695569064025487 : Int) * 221347668966165613801228992512) * (354156270345864982081966388019200 : Int) = (62508409260881874151008643268343 : Int) * 221347668966165613801228992512 * 3979283936470393057100745932800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) = N3.frac (62508409260881874151008643268343) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G023082P01.g.lo = N3.frac (12929605391) (549755813888) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G023082P01.g.hi = N3.frac (25859210823) (1099511627776) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G023082P01.l.lo = N3.frac (-192836005835) (1099511627776) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G023082P01.l.hi = N3.frac (-192836005539) (1099511627776) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G023082P01.a.lo = N3.frac (-84412474651) (549755813888) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G023082P01.a.hi = N3.frac (-42206237325) (274877906944) := by simp only [q11EdgeS005G023082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G023082PE.getD 1 dflt).g.lo = q11EdgeS005G023082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G023082PE.getD 1 dflt).g.lo = N3.frac (12929605391) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G023082PE.getD 1 dflt).g.hi = q11EdgeS005G023082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G023082PE.getD 1 dflt).g.hi = N3.frac (25859210823) (1099511627776) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G023082PE.getD 1 dflt).l.lo = q11EdgeS005G023082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G023082PE.getD 1 dflt).l.lo = N3.frac (-192836005835) (1099511627776) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G023082PE.getD 1 dflt).l.hi = q11EdgeS005G023082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G023082PE.getD 1 dflt).l.hi = N3.frac (-192836005539) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G023082PE.getD 1 dflt).a.lo = q11EdgeS005G023082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G023082PE.getD 1 dflt).a.lo = N3.frac (-84412474651) (549755813888) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G023082PE.getD 1 dflt).a.hi = q11EdgeS005G023082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G023082PE.getD 1 dflt).a.hi = N3.frac (-42206237325) (274877906944) := hBridge89.trans hBridge78
  have hInt91 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-5964096312109800000 : Int) * (-192836005539 : Int) * (110673834483082806900614496256 : Int) = (17970195460580232274627846875 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) = N3.frac (17970195460580232274627846875) (110673834483082806900614496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-5964096312109800000 : Int) * (-192836005835 : Int) * (110673834483082806900614496256 : Int) = (17970195488164177718135671875 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge100 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) = N3.frac (17970195488164177718135671875) (110673834483082806900614496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (14166250813834599283278655520768 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-1017232891774850593661 : Int) * (-42206237325 : Int) * (14166250813834599283278655520768 : Int) = (1717342913801815384898932263873 : Int) * 1288413005916900081800 * 274877906944 := by decide +kernel
  have hBridge105 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi) = N3.frac (1717342913801815384898932263873) (14166250813834599283278655520768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-1017232891774850593661 : Int) * (-84412474651 : Int) * (708312540691729964163932776038400 : Int) = (85867145691108002136721463787311 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge110 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo) = N3.frac (85867145691108002136721463787311) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (14166250813834599283278655520768 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (14166250813834599283278655520768 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((17970195460580232274627846875 : Int) * 14166250813834599283278655520768 + (1717342913801815384898932263873 : Int) * 110673834483082806900614496256) * (14166250813834599283278655520768 : Int) = (4017527932756085116051296663873 : Int) * 110673834483082806900614496256 * 14166250813834599283278655520768 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) = N3.frac (4017527932756085116051296663873) (14166250813834599283278655520768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((17970195488164177718135671875 : Int) * 708312540691729964163932776038400 + (85867145691108002136721463787311 : Int) * 110673834483082806900614496256) * (708312540691729964163932776038400 : Int) = (200876396815358739532789763787311 : Int) * 110673834483082806900614496256 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) = N3.frac (200876396815358739532789763787311) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G023082P02.g.lo = N3.frac (47932918427) (1099511627776) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G023082P02.g.hi = N3.frac (47932918435) (1099511627776) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G023082P02.l.lo = N3.frac (-19599334021) (137438953472) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G023082P02.l.hi = N3.frac (-78397336073) (549755813888) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G023082P02.a.lo = N3.frac (-40749940729) (137438953472) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G023082P02.a.hi = N3.frac (-162999762915) (549755813888) := by simp only [q11EdgeS005G023082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G023082PE.getD 2 dflt).g.lo = q11EdgeS005G023082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G023082PE.getD 2 dflt).g.lo = N3.frac (47932918427) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G023082PE.getD 2 dflt).g.hi = q11EdgeS005G023082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G023082PE.getD 2 dflt).g.hi = N3.frac (47932918435) (1099511627776) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G023082PE.getD 2 dflt).l.lo = q11EdgeS005G023082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G023082PE.getD 2 dflt).l.lo = N3.frac (-19599334021) (137438953472) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G023082PE.getD 2 dflt).l.hi = q11EdgeS005G023082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G023082PE.getD 2 dflt).l.hi = N3.frac (-78397336073) (549755813888) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G023082PE.getD 2 dflt).a.lo = q11EdgeS005G023082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G023082PE.getD 2 dflt).a.lo = N3.frac (-40749940729) (137438953472) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G023082PE.getD 2 dflt).a.hi = q11EdgeS005G023082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G023082PE.getD 2 dflt).a.hi = N3.frac (-162999762915) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-5964096312109800000 : Int) * (-78397336073 : Int) * (55336917241541403450307248128 : Int) = (7305769733628310785575240625 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge143 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) = N3.frac (7305769733628310785575240625) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-5964096312109800000 : Int) * (-19599334021 : Int) * (13834229310385350862576812032 : Int) = (1826442433663347459804778125 : Int) * 6442065029584500409 * 137438953472 := by decide +kernel
  have hBridge148 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) = N3.frac (1826442433663347459804778125) (13834229310385350862576812032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-1017232891774850593661 : Int) * (-162999762915 : Int) * (141662508138345992832786555207680 : Int) = (33161744037728100065258000376363 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge153 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi) = N3.frac (33161744037728100065258000376363) (141662508138345992832786555207680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-1017232891774850593661 : Int) * (-40749940729 : Int) * (177078135172932491040983194009600 : Int) = (41452180047414433304516213118869 : Int) * 1288413005916900081800 * 137438953472 := by decide +kernel
  have hBridge158 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo) = N3.frac (41452180047414433304516213118869) (177078135172932491040983194009600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((7305769733628310785575240625 : Int) * 141662508138345992832786555207680 + (33161744037728100065258000376363 : Int) * 55336917241541403450307248128) * (141662508138345992832786555207680 : Int) = (51864514555816575676330616376363 : Int) * 55336917241541403450307248128 * 141662508138345992832786555207680 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) = N3.frac (51864514555816575676330616376363) (141662508138345992832786555207680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (13834229310385350862576812032 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((1826442433663347459804778125 : Int) * 177078135172932491040983194009600 + (41452180047414433304516213118869 : Int) * 13834229310385350862576812032) * (177078135172932491040983194009600 : Int) = (64830643198305280790017373118869 : Int) * 13834229310385350862576812032 * 177078135172932491040983194009600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) = N3.frac (64830643198305280790017373118869) (177078135172932491040983194009600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G023082P03.g.lo = N3.frac (32135292519) (549755813888) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G023082P03.g.hi = N3.frac (64270585041) (1099511627776) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G023082P03.l.lo = N3.frac (-203788607119) (2199023255552) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G023082P03.l.hi = N3.frac (-50947151779) (549755813888) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G023082P03.a.lo = N3.frac (-117655373173) (274877906944) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G023082P03.a.hi = N3.frac (-235310746345) (549755813888) := by simp only [q11EdgeS005G023082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G023082PE.getD 3 dflt).g.lo = q11EdgeS005G023082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G023082PE.getD 3 dflt).g.lo = N3.frac (32135292519) (549755813888) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G023082PE.getD 3 dflt).g.hi = q11EdgeS005G023082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G023082PE.getD 3 dflt).g.hi = N3.frac (64270585041) (1099511627776) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G023082PE.getD 3 dflt).l.lo = q11EdgeS005G023082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G023082PE.getD 3 dflt).l.lo = N3.frac (-203788607119) (2199023255552) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G023082PE.getD 3 dflt).l.hi = q11EdgeS005G023082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G023082PE.getD 3 dflt).l.hi = N3.frac (-50947151779) (549755813888) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G023082PE.getD 3 dflt).a.lo = q11EdgeS005G023082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G023082PE.getD 3 dflt).a.lo = N3.frac (-117655373173) (274877906944) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G023082PE.getD 3 dflt).a.hi = q11EdgeS005G023082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G023082PE.getD 3 dflt).a.hi = N3.frac (-235310746345) (549755813888) := hBridge185.trans hBridge174
  have hInt187 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-5964096312109800000 : Int) * (-50947151779 : Int) * (55336917241541403450307248128 : Int) = (4747714375588002129895846875 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge191 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) = N3.frac (4747714375588002129895846875) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-5964096312109800000 : Int) * (-203788607119 : Int) * (221347668966165613801228992512 : Int) = (18990857502631575534213534375 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge196 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) = N3.frac (18990857502631575534213534375) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-1017232891774850593661 : Int) * (-235310746345 : Int) * (141662508138345992832786555207680 : Int) = (47873166194044540979047247183809 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge201 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi) = N3.frac (47873166194044540979047247183809) (141662508138345992832786555207680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-1017232891774850593661 : Int) * (-117655373173 : Int) * (354156270345864982081966388019200 : Int) = (119682915485619968893505543256353 : Int) * 1288413005916900081800 * 274877906944 := by decide +kernel
  have hBridge206 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo) = N3.frac (119682915485619968893505543256353) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((4747714375588002129895846875 : Int) * 141662508138345992832786555207680 + (47873166194044540979047247183809 : Int) * 55336917241541403450307248128) * (141662508138345992832786555207680 : Int) = (60027314995549826431580615183809 : Int) * 55336917241541403450307248128 * 141662508138345992832786555207680 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) = N3.frac (60027314995549826431580615183809) (141662508138345992832786555207680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((18990857502631575534213534375 : Int) * 354156270345864982081966388019200 + (119682915485619968893505543256353 : Int) * 221347668966165613801228992512) * (354156270345864982081966388019200 : Int) = (150068287489830489748247198256353 : Int) * 221347668966165613801228992512 * 354156270345864982081966388019200 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) = N3.frac (150068287489830489748247198256353) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G023082P04.g.lo = N3.frac (36420569117) (549755813888) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G023082P04.g.hi = N3.frac (72841138237) (1099511627776) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G023082P04.l.lo = N3.frac (-8353895665) (274877906944) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G023082P04.l.hi = N3.frac (-33415582659) (1099511627776) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G023082P04.a.lo = N3.frac (-599817106749) (1099511627776) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G023082P04.a.hi = N3.frac (-599817106747) (1099511627776) := by simp only [q11EdgeS005G023082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G023082PE.getD 4 dflt).g.lo = q11EdgeS005G023082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G023082PE.getD 4 dflt).g.lo = N3.frac (36420569117) (549755813888) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G023082PE.getD 4 dflt).g.hi = q11EdgeS005G023082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G023082PE.getD 4 dflt).g.hi = N3.frac (72841138237) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G023082PE.getD 4 dflt).l.lo = q11EdgeS005G023082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G023082PE.getD 4 dflt).l.lo = N3.frac (-8353895665) (274877906944) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G023082PE.getD 4 dflt).l.hi = q11EdgeS005G023082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G023082PE.getD 4 dflt).l.hi = N3.frac (-33415582659) (1099511627776) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G023082PE.getD 4 dflt).a.lo = q11EdgeS005G023082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G023082PE.getD 4 dflt).a.lo = N3.frac (-599817106749) (1099511627776) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G023082PE.getD 4 dflt).a.hi = q11EdgeS005G023082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G023082PE.getD 4 dflt).a.hi = N3.frac (-599817106747) (1099511627776) := hBridge233.trans hBridge222
  have hInt235 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-5964096312109800000 : Int) * (-33415582659 : Int) * (110673834483082806900614496256 : Int) = (3113964895367845071624346875 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge239 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) = N3.frac (3113964895367845071624346875) (110673834483082806900614496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-5964096312109800000 : Int) * (-8353895665 : Int) * (27668458620770701725153624064 : Int) = (778491223865258519125265625 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge244 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) = N3.frac (778491223865258519125265625) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-1017232891774850593661 : Int) * (-599817106747 : Int) * (1416625081383459928327865552076800 : Int) = (610153690032275056827936358530767 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge249 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi) = N3.frac (610153690032275056827936358530767) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-1017232891774850593661 : Int) * (-599817106749 : Int) * (1416625081383459928327865552076800 : Int) = (610153690034309522611486059718089 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge254 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo) = N3.frac (610153690034309522611486059718089) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((3113964895367845071624346875 : Int) * 1416625081383459928327865552076800 + (610153690032275056827936358530767 : Int) * 110673834483082806900614496256) * (1416625081383459928327865552076800 : Int) = (650012440692983473744727998530767 : Int) * 110673834483082806900614496256 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) = N3.frac (650012440692983473744727998530767) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((778491223865258519125265625 : Int) * 1416625081383459928327865552076800 + (610153690034309522611486059718089 : Int) * 27668458620770701725153624064) * (1416625081383459928327865552076800 : Int) = (650012440696210758790699659718089 : Int) * 27668458620770701725153624064 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) = N3.frac (650012440696210758790699659718089) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G023082P05.g.lo = N3.frac (72271244513) (1099511627776) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G023082P05.g.hi = N3.frac (18067811129) (274877906944) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G023082P05.l.lo = N3.frac (43574658219) (1099511627776) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G023082P05.l.hi = N3.frac (10893664555) (274877906944) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G023082P05.a.lo = N3.frac (-356470694709) (549755813888) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G023082P05.a.hi = N3.frac (-89117673677) (137438953472) := by simp only [q11EdgeS005G023082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G023082PE.getD 5 dflt).g.lo = q11EdgeS005G023082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G023082PE.getD 5 dflt).g.lo = N3.frac (72271244513) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G023082PE.getD 5 dflt).g.hi = q11EdgeS005G023082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G023082PE.getD 5 dflt).g.hi = N3.frac (18067811129) (274877906944) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G023082PE.getD 5 dflt).l.lo = q11EdgeS005G023082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G023082PE.getD 5 dflt).l.lo = N3.frac (43574658219) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G023082PE.getD 5 dflt).l.hi = q11EdgeS005G023082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G023082PE.getD 5 dflt).l.hi = N3.frac (10893664555) (274877906944) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G023082PE.getD 5 dflt).a.lo = q11EdgeS005G023082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G023082PE.getD 5 dflt).a.lo = N3.frac (-356470694709) (549755813888) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G023082PE.getD 5 dflt).a.hi = q11EdgeS005G023082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G023082PE.getD 5 dflt).a.hi = N3.frac (-89117673677) (137438953472) := hBridge281.trans hBridge270
  have hInt283 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-5964096312109800000 : Int) * (10893664555 : Int) * (27668458620770701725153624064 : Int) = (-1015169759341199148877171875 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge287 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) = N3.frac (-1015169759341199148877171875) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-5964096312109800000 : Int) * (43574658219 : Int) * (110673834483082806900614496256 : Int) = (-4060679037271607590631971875 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) = N3.frac (-4060679037271607590631971875) (110673834483082806900614496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-1017232891774850593661 : Int) * (-89117673677 : Int) * (177078135172932491040983194009600 : Int) = (90653428902702192561310722761497 : Int) * 1288413005916900081800 * 137438953472 := by decide +kernel
  have hBridge297 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi) = N3.frac (90653428902702192561310722761497) (177078135172932491040983194009600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-1017232891774850593661 : Int) * (-356470694709 : Int) * (708312540691729964163932776038400 : Int) = (362613715611826003137017741639649 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge302 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo) = N3.frac (362613715611826003137017741639649) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-1015169759341199148877171875 : Int) * 177078135172932491040983194009600 + (90653428902702192561310722761497 : Int) * 27668458620770701725153624064) * (177078135172932491040983194009600 : Int) = (84156342442918518008496822761497 : Int) * 27668458620770701725153624064 * 177078135172932491040983194009600 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) = N3.frac (84156342442918518008496822761497) (177078135172932491040983194009600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-4060679037271607590631971875 : Int) * 708312540691729964163932776038400 + (362613715611826003137017741639649 : Int) * 110673834483082806900614496256) * (708312540691729964163932776038400 : Int) = (336625369773287714556973121639649 : Int) * 110673834483082806900614496256 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) = N3.frac (336625369773287714556973121639649) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G023082P06.g.lo = N3.frac (30883067467) (549755813888) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G023082P06.g.hi = N3.frac (30883067469) (549755813888) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G023082P06.l.lo = N3.frac (31238918387) (274877906944) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G023082P06.l.hi = N3.frac (62477836775) (549755813888) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G023082P06.a.lo = N3.frac (-3167371995) (4294967296) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G023082P06.a.hi = N3.frac (-405423615359) (549755813888) := by simp only [q11EdgeS005G023082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G023082PE.getD 6 dflt).g.lo = q11EdgeS005G023082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G023082PE.getD 6 dflt).g.lo = N3.frac (30883067467) (549755813888) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G023082PE.getD 6 dflt).g.hi = q11EdgeS005G023082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G023082PE.getD 6 dflt).g.hi = N3.frac (30883067469) (549755813888) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G023082PE.getD 6 dflt).l.lo = q11EdgeS005G023082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G023082PE.getD 6 dflt).l.lo = N3.frac (31238918387) (274877906944) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G023082PE.getD 6 dflt).l.hi = q11EdgeS005G023082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G023082PE.getD 6 dflt).l.hi = N3.frac (62477836775) (549755813888) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G023082PE.getD 6 dflt).a.lo = q11EdgeS005G023082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G023082PE.getD 6 dflt).a.lo = N3.frac (-3167371995) (4294967296) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G023082PE.getD 6 dflt).a.hi = q11EdgeS005G023082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G023082PE.getD 6 dflt).a.hi = N3.frac (-405423615359) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-5964096312109800000 : Int) * (62477836775 : Int) * (55336917241541403450307248128 : Int) = (-5822247435912117816842109375 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge335 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) = N3.frac (-5822247435912117816842109375) (55336917241541403450307248128) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (310881557536749457585995776 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-5964096312109800000 : Int) * (31238918387 : Int) * (310881557536749457585995776 : Int) = (-32709255257409712426771875 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge340 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) = N3.frac (-32709255257409712426771875) (310881557536749457585995776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-1017232891774850593661 : Int) * (-405423615359 : Int) * (708312540691729964163932776038400 : Int) = (412410236645450301914110067639299 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge345 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi) = N3.frac (412410236645450301914110067639299) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (4294967296 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (1106738344830828069006144962560 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-1017232891774850593661 : Int) * (-3167371995 : Int) * (1106738344830828069006144962560 : Int) = (644390994760105523134195184739 : Int) * 1288413005916900081800 * 4294967296 := by decide +kernel
  have hBridge350 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo) = N3.frac (644390994760105523134195184739) (1106738344830828069006144962560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (55336917241541403450307248128 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-5822247435912117816842109375 : Int) * 708312540691729964163932776038400 + (412410236645450301914110067639299 : Int) * 55336917241541403450307248128) * (708312540691729964163932776038400 : Int) = (337885469465775193858531067639299 : Int) * 55336917241541403450307248128 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) = N3.frac (337885469465775193858531067639299) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (310881557536749457585995776 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (1106738344830828069006144962560 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (1106738344830828069006144962560 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-32709255257409712426771875 : Int) * 1106738344830828069006144962560 + (644390994760105523134195184739 : Int) * 310881557536749457585995776) * (1106738344830828069006144962560 : Int) = (527946046043726946894887309739 : Int) * 310881557536749457585995776 * 1106738344830828069006144962560 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) = N3.frac (527946046043726946894887309739) (1106738344830828069006144962560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G023082P07.g.lo = N3.frac (20487823405) (549755813888) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G023082P07.g.hi = N3.frac (1280488965) (34359738368) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G023082P07.l.lo = N3.frac (207730324157) (1099511627776) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G023082P07.l.hi = N3.frac (207730324233) (1099511627776) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G023082P07.a.lo = N3.frac (-447572927421) (549755813888) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G023082P07.a.hi = N3.frac (-111893231855) (137438953472) := by simp only [q11EdgeS005G023082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G023082PE.getD 7 dflt).g.lo = q11EdgeS005G023082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G023082PE.getD 7 dflt).g.lo = N3.frac (20487823405) (549755813888) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G023082PE.getD 7 dflt).g.hi = q11EdgeS005G023082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G023082PE.getD 7 dflt).g.hi = N3.frac (1280488965) (34359738368) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G023082PE.getD 7 dflt).l.lo = q11EdgeS005G023082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G023082PE.getD 7 dflt).l.lo = N3.frac (207730324157) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G023082PE.getD 7 dflt).l.hi = q11EdgeS005G023082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G023082PE.getD 7 dflt).l.hi = N3.frac (207730324233) (1099511627776) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G023082PE.getD 7 dflt).a.lo = q11EdgeS005G023082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G023082PE.getD 7 dflt).a.lo = N3.frac (-447572927421) (549755813888) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G023082PE.getD 7 dflt).a.hi = q11EdgeS005G023082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G023082PE.getD 7 dflt).a.hi = N3.frac (-111893231855) (137438953472) := hBridge377.trans hBridge366
  have hInt379 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-5964096312109800000 : Int) * (207730324233 : Int) * (110673834483082806900614496256 : Int) = (-19358182197990754973387240625 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge383 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) = N3.frac (-19358182197990754973387240625) (110673834483082806900614496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-5964096312109800000 : Int) * (207730324157 : Int) * (110673834483082806900614496256 : Int) = (-19358182190908390602756853125 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) = N3.frac (-19358182190908390602756853125) (110673834483082806900614496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (35415627034586498208196638801920 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-1017232891774850593661 : Int) * (-111893231855 : Int) * (35415627034586498208196638801920 : Int) = (22764295161979095986898933254231 : Int) * 1288413005916900081800 * 137438953472 := by decide +kernel
  have hBridge393 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi) = N3.frac (22764295161979095986898933254231) (35415627034586498208196638801920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-1017232891774850593661 : Int) * (-447572927421 : Int) * (708312540691729964163932776038400 : Int) = (455285903240599152629753515678281 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge398 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo) = N3.frac (455285903240599152629753515678281) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (35415627034586498208196638801920 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (35415627034586498208196638801920 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-19358182197990754973387240625 : Int) * 35415627034586498208196638801920 + (22764295161979095986898933254231 : Int) * 110673834483082806900614496256) * (35415627034586498208196638801920 : Int) = (16569676858622054395415016254231 : Int) * 110673834483082806900614496256 * 35415627034586498208196638801920 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) = N3.frac (16569676858622054395415016254231) (35415627034586498208196638801920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-19358182190908390602756853125 : Int) * 708312540691729964163932776038400 + (455285903240599152629753515678281 : Int) * 110673834483082806900614496256) * (708312540691729964163932776038400 : Int) = (331393537218785452772109655678281 : Int) * 110673834483082806900614496256 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) = N3.frac (331393537218785452772109655678281) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G023082P08.g.lo = N3.frac (9860162191) (1099511627776) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G023082P08.g.hi = N3.frac (9860162195) (1099511627776) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G023082P08.l.lo = N3.frac (579782932615) (2199023255552) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G023082P08.l.hi = N3.frac (579782932617) (2199023255552) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G023082P08.a.lo = N3.frac (-967683301021) (1099511627776) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G023082P08.a.hi = N3.frac (-967683301019) (1099511627776) := by simp only [q11EdgeS005G023082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G023082PE.getD 8 dflt).g.lo = q11EdgeS005G023082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G023082PE.getD 8 dflt).g.lo = N3.frac (9860162191) (1099511627776) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G023082PE.getD 8 dflt).g.hi = q11EdgeS005G023082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G023082PE.getD 8 dflt).g.hi = N3.frac (9860162195) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G023082PE.getD 8 dflt).l.lo = q11EdgeS005G023082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G023082PE.getD 8 dflt).l.lo = N3.frac (579782932615) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G023082PE.getD 8 dflt).l.hi = q11EdgeS005G023082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G023082PE.getD 8 dflt).l.hi = N3.frac (579782932617) (2199023255552) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G023082PE.getD 8 dflt).a.lo = q11EdgeS005G023082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G023082PE.getD 8 dflt).a.lo = N3.frac (-967683301021) (1099511627776) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G023082PE.getD 8 dflt).a.hi = q11EdgeS005G023082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G023082PE.getD 8 dflt).a.hi = N3.frac (-967683301019) (1099511627776) := hBridge425.trans hBridge414
  have hInt427 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-5964096312109800000 : Int) * (579782932617 : Int) * (221347668966165613801228992512 : Int) = (-54029394535082099601646040625 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge431 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) = N3.frac (-54029394535082099601646040625) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-5964096312109800000 : Int) * (579782932615 : Int) * (221347668966165613801228992512 : Int) = (-54029394534895721591892609375 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) = N3.frac (-54029394534895721591892609375) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-1017232891774850593661 : Int) * (-967683301019 : Int) * (1416625081383459928327865552076800 : Int) = (984359282617790596199408316240559 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge441 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi) = N3.frac (984359282617790596199408316240559) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-1017232891774850593661 : Int) * (-967683301021 : Int) * (1416625081383459928327865552076800 : Int) = (984359282619825061982958017427881 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge446 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo) = N3.frac (984359282619825061982958017427881) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-54029394535082099601646040625 : Int) * 1416625081383459928327865552076800 + (984359282617790596199408316240559 : Int) * 221347668966165613801228992512) * (1416625081383459928327865552076800 : Int) = (638571157593265158748873656240559 : Int) * 221347668966165613801228992512 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi)) = N3.frac (638571157593265158748873656240559) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-54029394534895721591892609375 : Int) * 1416625081383459928327865552076800 + (984359282619825061982958017427881 : Int) * 221347668966165613801228992512) * (1416625081383459928327865552076800 : Int) = (638571157596492443794845317427881 : Int) * 221347668966165613801228992512 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo)) = N3.frac (638571157596492443794845317427881) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G023082F00.g.lo = N3.frac (-15646510593) (274877906944) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G023082F00.g.hi = N3.frac (-30559591) (536870912) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G023082F00.l.lo = N3.frac (120549894883) (1099511627776) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G023082F00.l.hi = N3.frac (241099789769) (2199023255552) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G023082F00.a.lo = N3.frac (25186743853) (34359738368) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G023082F00.a.hi = N3.frac (402987901649) (549755813888) := by simp only [q11EdgeS005G023082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G023082FE.getD 0 dflt).g.lo = q11EdgeS005G023082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G023082FE.getD 0 dflt).g.lo = N3.frac (-15646510593) (274877906944) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G023082FE.getD 0 dflt).g.hi = q11EdgeS005G023082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G023082FE.getD 0 dflt).g.hi = N3.frac (-30559591) (536870912) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G023082FE.getD 0 dflt).l.lo = q11EdgeS005G023082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G023082FE.getD 0 dflt).l.lo = N3.frac (120549894883) (1099511627776) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G023082FE.getD 0 dflt).l.hi = q11EdgeS005G023082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G023082FE.getD 0 dflt).l.hi = N3.frac (241099789769) (2199023255552) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G023082FE.getD 0 dflt).a.lo = q11EdgeS005G023082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G023082FE.getD 0 dflt).a.lo = N3.frac (25186743853) (34359738368) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G023082FE.getD 0 dflt).a.hi = q11EdgeS005G023082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G023082FE.getD 0 dflt).a.hi = N3.frac (402987901649) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-5964096312109800000 : Int) * (241099789769 : Int) * (221347668966165613801228992512 : Int) = (-22467849484558452950697440625 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge479 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) = N3.frac (-22467849484558452950697440625) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-5964096312109800000 : Int) * (120549894883 : Int) * (110673834483082806900614496256 : Int) = (-11233924742139442968033646875 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge484 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) = N3.frac (-11233924742139442968033646875) (110673834483082806900614496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-1017232891774850593661 : Int) * (402987901649 : Int) * (708312540691729964163932776038400 : Int) = (-409932548544691352089928330846989 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge489 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi) = N3.frac (-409932548544691352089928330846989) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (44269533793233122760245798502400 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-1017232891774850593661 : Int) * (25186743853 : Int) * (44269533793233122760245798502400 : Int) = (-25620784283979632449884592515833 : Int) * 1288413005916900081800 * 34359738368 := by decide +kernel
  have hBridge494 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo) = N3.frac (-25620784283979632449884592515833) (44269533793233122760245798502400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-22467849484558452950697440625 : Int) * 708312540691729964163932776038400 + (-409932548544691352089928330846989 : Int) * 221347668966165613801228992512) * (708312540691729964163932776038400 : Int) = (-481829666895278401532160140846989 : Int) * 221347668966165613801228992512 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) = N3.frac (-481829666895278401532160140846989) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (44269533793233122760245798502400 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (44269533793233122760245798502400 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-11233924742139442968033646875 : Int) * 44269533793233122760245798502400 + (-25620784283979632449884592515833 : Int) * 110673834483082806900614496256) * (44269533793233122760245798502400 : Int) = (-30114354180835409637098051265833 : Int) * 110673834483082806900614496256 * 44269533793233122760245798502400 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) = N3.frac (-30114354180835409637098051265833) (44269533793233122760245798502400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G023082F01.g.lo = N3.frac (186922222159) (549755813888) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G023082F01.g.hi = N3.frac (373844444323) (1099511627776) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G023082F01.l.lo = N3.frac (1449908679125) (2199023255552) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G023082F01.l.hi = N3.frac (181238584891) (274877906944) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G023082F01.a.lo = N3.frac (619869033957) (549755813888) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G023082F01.a.hi = N3.frac (309934516979) (274877906944) := by simp only [q11EdgeS005G023082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G023082FE.getD 1 dflt).g.lo = q11EdgeS005G023082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G023082FE.getD 1 dflt).g.lo = N3.frac (186922222159) (549755813888) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G023082FE.getD 1 dflt).g.hi = q11EdgeS005G023082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G023082FE.getD 1 dflt).g.hi = N3.frac (373844444323) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G023082FE.getD 1 dflt).l.lo = q11EdgeS005G023082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G023082FE.getD 1 dflt).l.lo = N3.frac (1449908679125) (2199023255552) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G023082FE.getD 1 dflt).l.hi = q11EdgeS005G023082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G023082FE.getD 1 dflt).l.hi = N3.frac (181238584891) (274877906944) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G023082FE.getD 1 dflt).a.lo = q11EdgeS005G023082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G023082FE.getD 1 dflt).a.lo = N3.frac (619869033957) (549755813888) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G023082FE.getD 1 dflt).a.hi = q11EdgeS005G023082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G023082FE.getD 1 dflt).a.hi = N3.frac (309934516979) (274877906944) := hBridge521.trans hBridge510
  have hInt523 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-5964096312109800000 : Int) * (181238584891 : Int) * (27668458620770701725153624064 : Int) = (-16889443371256437790828621875 : Int) * 6442065029584500409 * 274877906944 := by decide +kernel
  have hBridge527 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) = N3.frac (-16889443371256437790828621875) (27668458620770701725153624064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-5964096312109800000 : Int) * (1449908679125 : Int) * (221347668966165613801228992512 : Int) = (-135115546969771935311998828125 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge532 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) = N3.frac (-135115546969771935311998828125) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (9571791090428783299512605081600 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-1017232891774850593661 : Int) * (309934516979 : Int) * (9571791090428783299512605081600 : Int) = (-8520961755875397318005768493787 : Int) * 1288413005916900081800 * 274877906944 := by decide +kernel
  have hBridge537 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi) = N3.frac (-8520961755875397318005768493787) (9571791090428783299512605081600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-1017232891774850593661 : Int) * (619869033957 : Int) * (708312540691729964163932776038400 : Int) = (-630551169933762168640652017946577 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge542 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo) = N3.frac (-630551169933762168640652017946577) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (27668458620770701725153624064 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (9571791090428783299512605081600 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-16889443371256437790828621875 : Int) * 9571791090428783299512605081600 + (-8520961755875397318005768493787 : Int) * 27668458620770701725153624064) * (354156270345864982081966388019200 : Int) = (-531460460119472104488819794270119 : Int) * 27668458620770701725153624064 * 9571791090428783299512605081600 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) = N3.frac (-531460460119472104488819794270119) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-135115546969771935311998828125 : Int) * 708312540691729964163932776038400 + (-630551169933762168640652017946577 : Int) * 221347668966165613801228992512) * (708312540691729964163932776038400 : Int) = (-1062920920237032361639048267946577 : Int) * 221347668966165613801228992512 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) = N3.frac (-1062920920237032361639048267946577) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G023082F02.g.lo = N3.frac (1327968966941) (1099511627776) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G023082F02.g.hi = N3.frac (663984483473) (549755813888) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G023082F02.l.lo = N3.frac (2317778339709) (2199023255552) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G023082F02.l.hi = N3.frac (2317778339711) (2199023255552) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G023082F02.a.lo = N3.frac (1404716181155) (1099511627776) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G023082F02.a.hi = N3.frac (1404716181157) (1099511627776) := by simp only [q11EdgeS005G023082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G023082FE.getD 2 dflt).g.lo = q11EdgeS005G023082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G023082FE.getD 2 dflt).g.lo = N3.frac (1327968966941) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G023082FE.getD 2 dflt).g.hi = q11EdgeS005G023082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G023082FE.getD 2 dflt).g.hi = N3.frac (663984483473) (549755813888) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G023082FE.getD 2 dflt).l.lo = q11EdgeS005G023082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G023082FE.getD 2 dflt).l.lo = N3.frac (2317778339709) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G023082FE.getD 2 dflt).l.hi = q11EdgeS005G023082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G023082FE.getD 2 dflt).l.hi = N3.frac (2317778339711) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G023082FE.getD 2 dflt).a.lo = q11EdgeS005G023082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G023082FE.getD 2 dflt).a.lo = N3.frac (1404716181155) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G023082FE.getD 2 dflt).a.hi = q11EdgeS005G023082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G023082FE.getD 2 dflt).a.hi = N3.frac (1404716181157) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-5964096312109800000 : Int) * (2317778339711 : Int) * (221347668966165613801228992512 : Int) = (-215991457002474223555191684375 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) = N3.frac (-215991457002474223555191684375) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-5964096312109800000 : Int) * (2317778339709 : Int) * (221347668966165613801228992512 : Int) = (-215991457002287845545438253125 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) = N3.frac (-215991457002287845545438253125) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-1017232891774850593661 : Int) * (1404716181157 : Int) * (1416625081383459928327865552076800 : Int) = (-1428923503081260001781714271845777 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi) = N3.frac (-1428923503081260001781714271845777) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-1017232891774850593661 : Int) * (1404716181155 : Int) * (283325016276691985665573110415360 : Int) = (-285784700615845107199632914131691 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo) = N3.frac (-285784700615845107199632914131691) (283325016276691985665573110415360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-215991457002474223555191684375 : Int) * 1416625081383459928327865552076800 + (-1428923503081260001781714271845777 : Int) * 221347668966165613801228992512) * (1416625081383459928327865552076800 : Int) = (-2811268827897095032534941051845777 : Int) * 221347668966165613801228992512 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) = N3.frac (-2811268827897095032534941051845777) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-215991457002287845545438253125 : Int) * 283325016276691985665573110415360 + (-285784700615845107199632914131691 : Int) * 221347668966165613801228992512) * (283325016276691985665573110415360 : Int) = (-562253765578773549497793878131691 : Int) * 221347668966165613801228992512 * 283325016276691985665573110415360 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) = N3.frac (-562253765578773549497793878131691) (283325016276691985665573110415360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G023082F03.g.lo = N3.frac (2653932752247) (1099511627776) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G023082F03.g.hi = N3.frac (1326966376127) (549755813888) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G023082F03.l.lo = N3.frac (2957198396609) (2199023255552) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G023082F03.l.hi = N3.frac (2957198396611) (2199023255552) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G023082F03.a.lo = N3.frac (743805359205) (549755813888) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G023082F03.a.hi = N3.frac (371902679603) (274877906944) := by simp only [q11EdgeS005G023082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G023082FE.getD 3 dflt).g.lo = q11EdgeS005G023082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G023082FE.getD 3 dflt).g.lo = N3.frac (2653932752247) (1099511627776) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G023082FE.getD 3 dflt).g.hi = q11EdgeS005G023082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G023082FE.getD 3 dflt).g.hi = N3.frac (1326966376127) (549755813888) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G023082FE.getD 3 dflt).l.lo = q11EdgeS005G023082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G023082FE.getD 3 dflt).l.lo = N3.frac (2957198396609) (2199023255552) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G023082FE.getD 3 dflt).l.hi = q11EdgeS005G023082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G023082FE.getD 3 dflt).l.hi = N3.frac (2957198396611) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G023082FE.getD 3 dflt).a.lo = q11EdgeS005G023082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G023082FE.getD 3 dflt).a.lo = N3.frac (743805359205) (549755813888) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G023082FE.getD 3 dflt).a.hi = q11EdgeS005G023082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G023082FE.getD 3 dflt).a.hi = N3.frac (371902679603) (274877906944) := hBridge617.trans hBridge606
  have hInt619 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-5964096312109800000 : Int) * (2957198396611 : Int) * (221347668966165613801228992512 : Int) = (-275578375803198105977810746875 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) = N3.frac (-275578375803198105977810746875) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-5964096312109800000 : Int) * (2957198396609 : Int) * (221347668966165613801228992512 : Int) = (-275578375803011727968057315625 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge628 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) = N3.frac (-275578375803011727968057315625) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-1017232891774850593661 : Int) * (371902679603 : Int) * (354156270345864982081966388019200 : Int) = (-378311638231375434347501225796583 : Int) * 1288413005916900081800 * 274877906944 := by decide +kernel
  have hBridge633 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi) = N3.frac (-378311638231375434347501225796583) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-1017232891774850593661 : Int) * (743805359205 : Int) * (141662508138345992832786555207680 : Int) = (-151324655292346727160645520199901 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge638 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo) = N3.frac (-151324655292346727160645520199901) (141662508138345992832786555207680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-275578375803198105977810746875 : Int) * 354156270345864982081966388019200 + (-378311638231375434347501225796583 : Int) * 221347668966165613801228992512) * (354156270345864982081966388019200 : Int) = (-819237039516492403911998420796583 : Int) * 221347668966165613801228992512 * 354156270345864982081966388019200 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)) = N3.frac (-819237039516492403911998420796583) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-275578375803011727968057315625 : Int) * 141662508138345992832786555207680 + (-151324655292346727160645520199901 : Int) * 221347668966165613801228992512) * (141662508138345992832786555207680 : Int) = (-327694815806274233060202202199901 : Int) * 221347668966165613801228992512 * 141662508138345992832786555207680 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)) = N3.frac (-327694815806274233060202202199901) (141662508138345992832786555207680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G023082F04.g.lo = N3.frac (4262271802733) (1099511627776) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G023082F04.g.hi = N3.frac (4262271803189) (1099511627776) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G023082F04.l.lo = N3.frac (1728953284001) (1099511627776) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G023082F04.l.hi = N3.frac (3457906568193) (2199023255552) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G023082F04.a.lo = N3.frac (768469235109) (549755813888) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G023082F04.a.hi = N3.frac (384234617555) (274877906944) := by simp only [q11EdgeS005G023082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G023082FE.getD 4 dflt).g.lo = q11EdgeS005G023082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G023082FE.getD 4 dflt).g.lo = N3.frac (4262271802733) (1099511627776) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G023082FE.getD 4 dflt).g.hi = q11EdgeS005G023082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G023082FE.getD 4 dflt).g.hi = N3.frac (4262271803189) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G023082FE.getD 4 dflt).l.lo = q11EdgeS005G023082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G023082FE.getD 4 dflt).l.lo = N3.frac (1728953284001) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G023082FE.getD 4 dflt).l.hi = q11EdgeS005G023082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G023082FE.getD 4 dflt).l.hi = N3.frac (3457906568193) (2199023255552) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G023082FE.getD 4 dflt).a.lo = q11EdgeS005G023082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G023082FE.getD 4 dflt).a.lo = N3.frac (768469235109) (549755813888) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G023082FE.getD 4 dflt).a.hi = q11EdgeS005G023082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G023082FE.getD 4 dflt).a.hi = N3.frac (384234617555) (274877906944) := hBridge665.trans hBridge654
  have hInt667 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-5964096312109800000 : Int) * (3457906568193 : Int) * (221347668966165613801228992512 : Int) = (-322238872046564467896931115625 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge671 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.hi) = N3.frac (-322238872046564467896931115625) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-5964096312109800000 : Int) * (1728953284001 : Int) * (110673834483082806900614496256 : Int) = (-161119436014382683982739215625 : Int) * 6442065029584500409 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.lo) = N3.frac (-161119436014382683982739215625) (110673834483082806900614496256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (70831254069172996416393277603840 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-1017232891774850593661 : Int) * (384234617555 : Int) * (70831254069172996416393277603840 : Int) = (-78171218227095284604519808463771 : Int) * 1288413005916900081800 * 274877906944 := by decide +kernel
  have hBridge681 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.hi) = N3.frac (-78171218227095284604519808463771) (70831254069172996416393277603840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-1017232891774850593661 : Int) * (768469235109 : Int) * (708312540691729964163932776038400 : Int) = (-781712182269935613153423234044049 : Int) * 1288413005916900081800 * 549755813888 := by decide +kernel
  have hBridge686 : (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.lo) = N3.frac (-781712182269935613153423234044049) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (70831254069172996416393277603840 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (70831254069172996416393277603840 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-322238872046564467896931115625 : Int) * 70831254069172996416393277603840 + (-78171218227095284604519808463771 : Int) * 221347668966165613801228992512) * (70831254069172996416393277603840 : Int) = (-181287657281995914331537765463771 : Int) * 221347668966165613801228992512 * 70831254069172996416393277603840 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.hi)) = N3.frac (-181287657281995914331537765463771) (70831254069172996416393277603840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (110673834483082806900614496256 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-161119436014382683982739215625 : Int) * 708312540691729964163932776038400 + (-781712182269935613153423234044049 : Int) * 110673834483082806900614496256) * (708312540691729964163932776038400 : Int) = (-1812876572761984790642954214044049 : Int) * 110673834483082806900614496256 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.lo)) = N3.frac (-1812876572761984790642954214044049) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G023082E0.g.lo = N3.frac (-11719356761) (274877906944) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G023082E0.g.hi = N3.frac (-23438713517) (549755813888) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G023082E0.l.lo = N3.frac (-318484144809) (2199023255552) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G023082E0.l.hi = N3.frac (-79621036189) (549755813888) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G023082E0.a.lo = N3.frac (317881292403) (1099511627776) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G023082E0.a.hi = N3.frac (317881292405) (1099511627776) := by simp only [q11EdgeS005G023082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (1495592357879497390548844544 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-5964096312109800000 : Int) * (-79621036189 : Int) * (1495592357879497390548844544 : Int) = (200535273775834385448290625 : Int) * 6442065029584500409 * 549755813888 := by decide +kernel
  have hBridge707 : (q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) = N3.frac (200535273775834385448290625) (1495592357879497390548844544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-5964096312109800000 : Int) * (-318484144809 : Int) * (221347668966165613801228992512 : Int) = (29679220523762506304812940625 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) = N3.frac (29679220523762506304812940625) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-1017232891774850593661 : Int) * (317881292405 : Int) * (283325016276691985665573110415360 : Int) = (-64671861262853000197748036088941 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge717 : (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi) = N3.frac (-64671861262853000197748036088941) (283325016276691985665573110415360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-1017232891774850593661 : Int) * (317881292403 : Int) * (1416625081383459928327865552076800 : Int) = (-323359306312230535205190479257383 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge722 : (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo) = N3.frac (-323359306312230535205190479257383) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (1495592357879497390548844544 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((200535273775834385448290625 : Int) * 283325016276691985665573110415360 + (-64671861262853000197748036088941 : Int) * 1495592357879497390548844544) * (283325016276691985665573110415360 : Int) = (-26682458998758934218423860088941 : Int) * 1495592357879497390548844544 * 283325016276691985665573110415360 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)) = N3.frac (-26682458998758934218423860088941) (283325016276691985665573110415360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((29679220523762506304812940625 : Int) * 1416625081383459928327865552076800 + (-323359306312230535205190479257383 : Int) * 221347668966165613801228992512) * (1416625081383459928327865552076800 : Int) = (-133412294960150494854387659257383 : Int) * 221347668966165613801228992512 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)) = N3.frac (-133412294960150494854387659257383) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G023082E2.g.lo = N3.frac (-189349061377) (549755813888) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G023082E2.g.hi = N3.frac (-378698122749) (1099511627776) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G023082E2.l.lo = N3.frac (1456762785719) (2199023255552) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G023082E2.l.hi = N3.frac (1456762785721) (2199023255552) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G023082E2.a.lo = N3.frac (-1241362030101) (1099511627776) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G023082E2.a.hi = N3.frac (-1241362030099) (1099511627776) := by simp only [q11EdgeS005G023082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-5964096312109800000 : Int) * (1456762785721 : Int) * (221347668966165613801228992512 : Int) = (-135754274342772108044127590625 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) = N3.frac (-135754274342772108044127590625) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-5964096312109800000 : Int) * (1456762785719 : Int) * (221347668966165613801228992512 : Int) = (-135754274342585730034374159375 : Int) * 6442065029584500409 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) = N3.frac (-135754274342585730034374159375) (221347668966165613801228992512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-1017232891774850593661 : Int) * (-1241362030099 : Int) * (1416625081383459928327865552076800 : Int) = (1262754287617104892179434300602439 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi) = N3.frac (1262754287617104892179434300602439) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-1017232891774850593661 : Int) * (-1241362030101 : Int) * (1416625081383459928327865552076800 : Int) = (1262754287619139357962984001789761 : Int) * 1288413005916900081800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo) = N3.frac (1262754287619139357962984001789761) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-135754274342772108044127590625 : Int) * 1416625081383459928327865552076800 + (1262754287617104892179434300602439 : Int) * 221347668966165613801228992512) * (1416625081383459928327865552076800 : Int) = (393926931823363400697017720602439 : Int) * 221347668966165613801228992512 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi)) = N3.frac (393926931823363400697017720602439) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (221347668966165613801228992512 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-135754274342585730034374159375 : Int) * 1416625081383459928327865552076800 + (1262754287619139357962984001789761 : Int) * 221347668966165613801228992512) * (1416625081383459928327865552076800 : Int) = (393926931826590685742989381789761 : Int) * 221347668966165613801228992512 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo)) = N3.frac (393926931826590685742989381789761) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (28332501627669198566557311041536 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((5000672724595590454846821837721 : Int) * 708312540691729964163932776038400 - (200876396815358739532789763787311 : Int) * 28332501627669198566557311041536) * (354156270345864982081966388019200 : Int) = (-37929789350234489080809608922143 : Int) * 28332501627669198566557311041536 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))) = N3.frac (-37929789350234489080809608922143) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (14166250813834599283278655520768 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((62508409260881874151008643268343 : Int) * 14166250813834599283278655520768 - (4017527932756085116051296663873 : Int) * 354156270345864982081966388019200) * (177078135172932491040983194009600 : Int) = (-18964894529010126875136886664241 : Int) * 354156270345864982081966388019200 * 14166250813834599283278655520768 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))) = N3.frac (-18964894529010126875136886664241) (177078135172932491040983194009600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-37929789350234489080809608922143 : Int) * (33202150344924842070184348876800000000000000 : Int) = (-265508525451641423565667262455001 : Int) * 93750000000 * 354156270345864982081966388019200 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)))) = N3.frac (-265508525451641423565667262455001) (33202150344924842070184348876800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (5533691724154140345030724812800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-18964894529010126875136886664241 : Int) * (5533691724154140345030724812800000000000000 : Int) = (-44251420567690296041986068883229 : Int) * 93750000000 * 177078135172932491040983194009600 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)))) = N3.frac (-44251420567690296041986068883229) (5533691724154140345030724812800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 33202150344924842070184348876800000000000000 + (-265508525451641423565667262455001 : Int) * 1) * (33202150344924842070184348876800000000000000 : Int) = (-265508525451641423565667262455001 : Int) * 1 * 33202150344924842070184348876800000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) = N3.frac (-265508525451641423565667262455001) (33202150344924842070184348876800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (5533691724154140345030724812800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (5533691724154140345030724812800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 5533691724154140345030724812800000000000000 + (-44251420567690296041986068883229 : Int) * 1) * (5533691724154140345030724812800000000000000 : Int) = (-44251420567690296041986068883229 : Int) * 1 * 5533691724154140345030724812800000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) = N3.frac (-44251420567690296041986068883229) (5533691724154140345030724812800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (14166250813834599283278655520768 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((4017527932756085116051296663873 : Int) * 177078135172932491040983194009600 - (64830643198305280790017373118869 : Int) * 14166250813834599283278655520768) * (354156270345864982081966388019200 : Int) = (-29223088077708433678752329640913 : Int) * 14166250813834599283278655520768 * 177078135172932491040983194009600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))) = N3.frac (-29223088077708433678752329640913) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (88539067586466245520491597004800 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((200876396815358739532789763787311 : Int) * 141662508138345992832786555207680 - (51864514555816575676330616376363 : Int) * 708312540691729964163932776038400) * (88539067586466245520491597004800 : Int) = (-7305771995465517356107914761813 : Int) * 708312540691729964163932776038400 * 141662508138345992832786555207680 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))) = N3.frac (-7305771995465517356107914761813) (88539067586466245520491597004800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-29223088077708433678752329640913 : Int) * (1 : Int) = (0 : Int) * 1 * 354156270345864982081966388019200 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (88539067586466245520491597004800 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-7305771995465517356107914761813 : Int) * (1 : Int) = (0 : Int) * 1 * 88539067586466245520491597004800 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-265508525451641423565667262455001 : Int) * 1 + (0 : Int) * 33202150344924842070184348876800000000000000) * (33202150344924842070184348876800000000000000 : Int) = (-265508525451641423565667262455001 : Int) * 33202150344924842070184348876800000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) = N3.frac (-265508525451641423565667262455001) (33202150344924842070184348876800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (5533691724154140345030724812800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (5533691724154140345030724812800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-44251420567690296041986068883229 : Int) * 1 + (0 : Int) * 5533691724154140345030724812800000000000000) * (5533691724154140345030724812800000000000000 : Int) = (-44251420567690296041986068883229 : Int) * 5533691724154140345030724812800000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) = N3.frac (-44251420567690296041986068883229) (5533691724154140345030724812800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((51864514555816575676330616376363 : Int) * 354156270345864982081966388019200 - (150068287489830489748247198256353 : Int) * 141662508138345992832786555207680) * (708312540691729964163932776038400 : Int) = (-40814002200578101114841314630891 : Int) * 141662508138345992832786555207680 * 354156270345864982081966388019200 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))) = N3.frac (-40814002200578101114841314630891) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((64830643198305280790017373118869 : Int) * 141662508138345992832786555207680 - (60027314995549826431580615183809 : Int) * 177078135172932491040983194009600) * (708312540691729964163932776038400 : Int) = (-40814002184528008997833583443569 : Int) * 177078135172932491040983194009600 * 141662508138345992832786555207680 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))) = N3.frac (-40814002184528008997833583443569) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (10624688110375949462458991640576000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-40814002200578101114841314630891 : Int) * (10624688110375949462458991640576000000000000 : Int) = (-175831058090266277627714138664081904061423 : Int) * 15000000000 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)))) = N3.frac (-175831058090266277627714138664081904061423) (10624688110375949462458991640576000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (3541562703458649820819663880192000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-40814002184528008997833583443569 : Int) * (3541562703458649820819663880192000000000000 : Int) = (-58610352673706925139069041428878960512319 : Int) * 15000000000 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)))) = N3.frac (-58610352673706925139069041428878960512319) (3541562703458649820819663880192000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (10624688110375949462458991640576000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (2392947772607195824878151270400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-265508525451641423565667262455001 : Int) * 10624688110375949462458991640576000000000000 + (-175831058090266277627714138664081904061423 : Int) * 33202150344924842070184348876800000000000000) * (2392947772607195824878151270400000000000000 : Int) = (-39601589679105631930684548244390862172753 : Int) * 33202150344924842070184348876800000000000000 * 10624688110375949462458991640576000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) = N3.frac (-39601589679105631930684548244390862172753) (2392947772607195824878151270400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (5533691724154140345030724812800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (3541562703458649820819663880192000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (88539067586466245520491597004800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-44251420567690296041986068883229 : Int) * 3541562703458649820819663880192000000000000 + (-58610352673706925139069041428878960512319 : Int) * 5533691724154140345030724812800000000000000) * (88539067586466245520491597004800000000000000 : Int) = (-1465258817550695857559770772393751114939639 : Int) * 5533691724154140345030724812800000000000000 * 3541562703458649820819663880192000000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) = N3.frac (-1465258817550695857559770772393751114939639) (88539067586466245520491597004800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((60027314995549826431580615183809 : Int) * 1416625081383459928327865552076800 - (650012440696210758790699659718089 : Int) * 141662508138345992832786555207680) * (1416625081383459928327865552076800 : Int) = (-49739290740712494474893507879999 : Int) * 141662508138345992832786555207680 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))) = N3.frac (-49739290740712494474893507879999) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((150068287489830489748247198256353 : Int) * 1416625081383459928327865552076800 - (650012440692983473744727998530767 : Int) * 354156270345864982081966388019200) * (283325016276691985665573110415360 : Int) = (-9947858146732302950347841101071 : Int) * 354156270345864982081966388019200 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))) = N3.frac (-9947858146732302950347841101071) (283325016276691985665573110415360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-49739290740712494474893507879999 : Int) * (531234405518797473122949582028800000000000000 : Int) = (-10293005777969346951451156840127834649385471 : Int) * 375000000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)))) = N3.frac (-10293005777969346951451156840127834649385471) (531234405518797473122949582028800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (35415627034586498208196638801920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-9947858146732302950347841101071 : Int) * (35415627034586498208196638801920000000000000 : Int) = (-686200385100681553997338498986415718326853 : Int) * 375000000000 * 283325016276691985665573110415360 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)))) = N3.frac (-686200385100681553997338498986415718326853) (35415627034586498208196638801920000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (2392947772607195824878151270400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-39601589679105631930684548244390862172753 : Int) * 531234405518797473122949582028800000000000000 + (-10293005777969346951451156840127834649385471 : Int) * 2392947772607195824878151270400000000000000) * (531234405518797473122949582028800000000000000 : Int) = (-19084558686730797240063126550382606051736637 : Int) * 2392947772607195824878151270400000000000000 * 531234405518797473122949582028800000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) = N3.frac (-19084558686730797240063126550382606051736637) (531234405518797473122949582028800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (88539067586466245520491597004800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (35415627034586498208196638801920000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (177078135172932491040983194009600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-1465258817550695857559770772393751114939639 : Int) * 35415627034586498208196638801920000000000000 + (-686200385100681553997338498986415718326853 : Int) * 88539067586466245520491597004800000000000000) * (177078135172932491040983194009600000000000000 : Int) = (-6361519560604799485106234039719580821513543 : Int) * 88539067586466245520491597004800000000000000 * 35415627034586498208196638801920000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) = N3.frac (-6361519560604799485106234039719580821513543) (177078135172932491040983194009600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((650012440692983473744727998530767 : Int) * 708312540691729964163932776038400 - (336625369773287714556973121639649 : Int) * 1416625081383459928327865552076800) * (1416625081383459928327865552076800 : Int) = (-23238298853591955369218244748531 : Int) * 1416625081383459928327865552076800 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))) = N3.frac (-23238298853591955369218244748531) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((650012440696210758790699659718089 : Int) * 177078135172932491040983194009600 - (84156342442918518008496822761497 : Int) * 1416625081383459928327865552076800) * (1416625081383459928327865552076800 : Int) = (-23238298847137385277274922373887 : Int) * 1416625081383459928327865552076800 * 177078135172932491040983194009600 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))) = N3.frac (-23238298847137385277274922373887) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (10624688110375949462458991640576000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-23238298853591955369218244748531 : Int) * (10624688110375949462458991640576000000000000 : Int) = (-121236153348450219749973872003071209593447 : Int) * 7500000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)))) = N3.frac (-121236153348450219749973872003071209593447) (10624688110375949462458991640576000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (10624688110375949462458991640576000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-23238298847137385277274922373887 : Int) * (10624688110375949462458991640576000000000000 : Int) = (-121236153314776186448512760922235538564419 : Int) * 7500000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)))) = N3.frac (-121236153314776186448512760922235538564419) (10624688110375949462458991640576000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (10624688110375949462458991640576000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-19084558686730797240063126550382606051736637 : Int) * 10624688110375949462458991640576000000000000 + (-121236153348450219749973872003071209593447 : Int) * 531234405518797473122949582028800000000000000) * (531234405518797473122949582028800000000000000 : Int) = (-25146366354153308227561820150536166531408987 : Int) * 531234405518797473122949582028800000000000000 * 10624688110375949462458991640576000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) = N3.frac (-25146366354153308227561820150536166531408987) (531234405518797473122949582028800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (177078135172932491040983194009600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (10624688110375949462458991640576000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-6361519560604799485106234039719580821513543 : Int) * 10624688110375949462458991640576000000000000 + (-121236153314776186448512760922235538564419 : Int) * 177078135172932491040983194009600000000000000) * (531234405518797473122949582028800000000000000 : Int) = (-25146366347553207777744340165270519392761579 : Int) * 177078135172932491040983194009600000000000000 * 10624688110375949462458991640576000000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) = N3.frac (-25146366347553207777744340165270519392761579) (531234405518797473122949582028800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (1106738344830828069006144962560 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((84156342442918518008496822761497 : Int) * 1106738344830828069006144962560 - (527946046043726946894887309739 : Int) * 177078135172932491040983194009600) * (177078135172932491040983194009600 : Int) = (-315024924077793494685146796743 : Int) * 177078135172932491040983194009600 * 1106738344830828069006144962560 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))) = N3.frac (-315024924077793494685146796743) (177078135172932491040983194009600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (14166250813834599283278655520768 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((336625369773287714556973121639649 : Int) * 708312540691729964163932776038400 - (337885469465775193858531067639299 : Int) * 708312540691729964163932776038400) * (14166250813834599283278655520768 : Int) = (-25201993849749586031158919993 : Int) * 708312540691729964163932776038400 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))) = N3.frac (-25201993849749586031158919993) (14166250813834599283278655520768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (16601075172462421035092174438400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-315024924077793494685146796743 : Int) * (16601075172462421035092174438400000000000000 : Int) = (-25332635244541699300159514479009067913533 : Int) * 93750000000 * 177078135172932491040983194009600 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)))) = N3.frac (-25332635244541699300159514479009067913533) (16601075172462421035092174438400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (14166250813834599283278655520768 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (1328086013796993682807373955072000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-25201993849749586031158919993 : Int) * (1328086013796993682807373955072000000000000 : Int) = (-2026610813413710619786451417265403609283 : Int) * 93750000000 * 14166250813834599283278655520768 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)))) = N3.frac (-2026610813413710619786451417265403609283) (1328086013796993682807373955072000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (16601075172462421035092174438400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (177078135172932491040983194009600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-25146366354153308227561820150536166531408987 : Int) * 16601075172462421035092174438400000000000000 + (-25332635244541699300159514479009067913533 : Int) * 531234405518797473122949582028800000000000000) * (177078135172932491040983194009600000000000000 : Int) = (-8652336893992880868388974871288152234880681 : Int) * 531234405518797473122949582028800000000000000 * 16601075172462421035092174438400000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))))) = N3.frac (-8652336893992880868388974871288152234880681) (177078135172932491040983194009600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (1328086013796993682807373955072000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-25146366347553207777744340165270519392761579 : Int) * 1328086013796993682807373955072000000000000 + (-2026610813413710619786451417265403609283 : Int) * 531234405518797473122949582028800000000000000) * (531234405518797473122949582028800000000000000 : Int) = (-25957010672918692025658920732176680836474779 : Int) * 531234405518797473122949582028800000000000000 * 1328086013796993682807373955072000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))))) = N3.frac (-25957010672918692025658920732176680836474779) (531234405518797473122949582028800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((337885469465775193858531067639299 : Int) * 708312540691729964163932776038400 - (331393537218785452772109655678281 : Int) * 708312540691729964163932776038400) * (354156270345864982081966388019200 : Int) = (3245966123494870543210705980509 : Int) * 708312540691729964163932776038400 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo))) = N3.frac (3245966123494870543210705980509) (354156270345864982081966388019200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (1106738344830828069006144962560 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (35415627034586498208196638801920 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (35415627034586498208196638801920 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((527946046043726946894887309739 : Int) * 35415627034586498208196638801920 - (16569676858622054395415016254231 : Int) * 1106738344830828069006144962560) * (35415627034586498208196638801920 : Int) = (324596614777207905221377657417 : Int) * 1106738344830828069006144962560 * 35415627034586498208196638801920 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi))) = N3.frac (324596614777207905221377657417) (35415627034586498208196638801920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (3245966123494870543210705980509 : Int) * (33202150344924842070184348876800000000000000 : Int) = (304309324074398147302508815129508044019491 : Int) * 93750000000 * 354156270345864982081966388019200 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)))) = N3.frac (304309324074398147302508815129508044019491) (33202150344924842070184348876800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (35415627034586498208196638801920 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (3320215034492484207018434887680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (324596614777207905221377657417 : Int) * (3320215034492484207018434887680000000000000 : Int) = (30430932635038644499726947477622372342583 : Int) * 93750000000 * 35415627034586498208196638801920 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)))) = N3.frac (30430932635038644499726947477622372342583) (3320215034492484207018434887680000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (177078135172932491040983194009600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (14357686635643174949268907622400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-8652336893992880868388974871288152234880681 : Int) * 33202150344924842070184348876800000000000000 + (304309324074398147302508815129508044019491 : Int) * 177078135172932491040983194009600000000000000) * (14357686635643174949268907622400000000000000 : Int) = (-569947608021304655360183339778171027035951 : Int) * 177078135172932491040983194009600000000000000 * 33202150344924842070184348876800000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo))))) = N3.frac (-569947608021304655360183339778171027035951) (14357686635643174949268907622400000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (3320215034492484207018434887680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-25957010672918692025658920732176680836474779 : Int) * 3320215034492484207018434887680000000000000 + (30430932635038644499726947477622372342583 : Int) * 531234405518797473122949582028800000000000000) * (531234405518797473122949582028800000000000000 : Int) = (-21088061451312508905702609135757101261661499 : Int) * 531234405518797473122949582028800000000000000 * 3320215034492484207018434887680000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi))))) = N3.frac (-21088061451312508905702609135757101261661499) (531234405518797473122949582028800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (35415627034586498208196638801920 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((16569676858622054395415016254231 : Int) * 1416625081383459928327865552076800 - (638571157596492443794845317427881 : Int) * 35415627034586498208196638801920) * (1416625081383459928327865552076800 : Int) = (24215916748389732021755332741359 : Int) * 35415627034586498208196638801920 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))) = N3.frac (24215916748389732021755332741359) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((331393537218785452772109655678281 : Int) * 1416625081383459928327865552076800 - (638571157593265158748873656240559 : Int) * 708312540691729964163932776038400) * (1416625081383459928327865552076800 : Int) = (24215916844305746795345655116003 : Int) * 708312540691729964163932776038400 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))) = N3.frac (24215916844305746795345655116003) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (44269533793233122760245798502400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (24215916748389732021755332741359 : Int) * (44269533793233122760245798502400000000000000 : Int) = (756747398379107153430390904160216972419547 : Int) * 93750000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo)))) = N3.frac (756747398379107153430390904160216972419547) (44269533793233122760245798502400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (132808601379699368280737395507200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (24215916844305746795345655116003 : Int) * (132808601379699368280737395507200000000000000 : Int) = (2270242204129447845219349420329935594883997 : Int) * 93750000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi)))) = N3.frac (2270242204129447845219349420329935594883997) (132808601379699368280737395507200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (14357686635643174949268907622400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (44269533793233122760245798502400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-569947608021304655360183339778171027035951 : Int) * 44269533793233122760245798502400000000000000 + (756747398379107153430390904160216972419547 : Int) * 14357686635643174949268907622400000000000000) * (531234405518797473122949582028800000000000000 : Int) = (-12007092716238986407162092721869724331295623 : Int) * 14357686635643174949268907622400000000000000 * 44269533793233122760245798502400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))))) = N3.frac (-12007092716238986407162092721869724331295623) (531234405518797473122949582028800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (132808601379699368280737395507200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-21088061451312508905702609135757101261661499 : Int) * 132808601379699368280737395507200000000000000 + (2270242204129447845219349420329935594883997 : Int) * 531234405518797473122949582028800000000000000) * (531234405518797473122949582028800000000000000 : Int) = (-12007092634794717524825211454437358882125511 : Int) * 531234405518797473122949582028800000000000000 * 132808601379699368280737395507200000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))))) = N3.frac (-12007092634794717524825211454437358882125511) (531234405518797473122949582028800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (44269533793233122760245798502400 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (70831254069172996416393277603840 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-531460460119472104488819794270119 : Int) * 44269533793233122760245798502400 - (-30114354180835409637098051265833 : Int) * 354156270345864982081966388019200) * (70831254069172996416393277603840 : Int) = (-58109125334557765478407076828691 : Int) * 354156270345864982081966388019200 * 44269533793233122760245798502400 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo))) = N3.frac (-58109125334557765478407076828691) (70831254069172996416393277603840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-1062920920237032361639048267946577 : Int) * 708312540691729964163932776038400 - (-481829666895278401532160140846989 : Int) * 708312540691729964163932776038400) * (177078135172932491040983194009600 : Int) = (-145272813335438490026722031774897 : Int) * 708312540691729964163932776038400 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi))) = N3.frac (-145272813335438490026722031774897) (177078135172932491040983194009600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (70831254069172996416393277603840 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (4426953379323312276024579850240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-58109125334557765478407076828691 : Int) * (4426953379323312276024579850240000000000000 : Int) = (-2826217516560617993637085881136076302411527 : Int) * 187500000000 * 70831254069172996416393277603840 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)))) = N3.frac (-2826217516560617993637085881136076302411527) (4426953379323312276024579850240000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (177078135172932491040983194009600 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-145272813335438490026722031774897 : Int) * (33202150344924842070184348876800000000000000 : Int) = (-21196631374065156951029434286465021992523527 : Int) * 187500000000 * 177078135172932491040983194009600 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)))) = N3.frac (-21196631374065156951029434286465021992523527) (33202150344924842070184348876800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (4426953379323312276024579850240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (4426953379323312276024579850240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 4426953379323312276024579850240000000000000 + (-2826217516560617993637085881136076302411527 : Int) * 1) * (4426953379323312276024579850240000000000000 : Int) = (-2826217516560617993637085881136076302411527 : Int) * 1 * 4426953379323312276024579850240000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo))))) = N3.frac (-2826217516560617993637085881136076302411527) (4426953379323312276024579850240000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 33202150344924842070184348876800000000000000 + (-21196631374065156951029434286465021992523527 : Int) * 1) * (33202150344924842070184348876800000000000000 : Int) = (-21196631374065156951029434286465021992523527 : Int) * 1 * 33202150344924842070184348876800000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi))))) = N3.frac (-21196631374065156951029434286465021992523527) (33202150344924842070184348876800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-2811268827897095032534941051845777 : Int) * 708312540691729964163932776038400 - (-1062920920237032361639048267946577 : Int) * 1416625081383459928327865552076800) * (1416625081383459928327865552076800 : Int) = (-685426987423030309256844515952623 : Int) * 1416625081383459928327865552076800 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo))) = N3.frac (-685426987423030309256844515952623) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-562253765578773549497793878131691 : Int) * 354156270345864982081966388019200 - (-531460460119472104488819794270119 : Int) * 283325016276691985665573110415360) * (1416625081383459928327865552076800 : Int) = (-685426987415979329533690213577979 : Int) * 283325016276691985665573110415360 * 354156270345864982081966388019200 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi))) = N3.frac (-685426987415979329533690213577979) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (424987524415037978498359665623040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-685426987423030309256844515952623 : Int) * (424987524415037978498359665623040000000000000 : Int) = (-44695232232324712835769795714144682653614963 : Int) * 300000000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)))) = N3.frac (-44695232232324712835769795714144682653614963) (424987524415037978498359665623040000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (141662508138345992832786555207680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-685426987415979329533690213577979 : Int) * (141662508138345992832786555207680000000000000 : Int) = (-14898410743954977827888677975089487616532933 : Int) * 300000000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)))) = N3.frac (-14898410743954977827888677975089487616532933) (141662508138345992832786555207680000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (4426953379323312276024579850240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (424987524415037978498359665623040000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (84997504883007595699671933124608000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-2826217516560617993637085881136076302411527 : Int) * 424987524415037978498359665623040000000000000 + (-44695232232324712835769795714144682653614963 : Int) * 4426953379323312276024579850240000000000000) * (84997504883007595699671933124608000000000000 : Int) = (-63202422764428808044986008060641601537024311 : Int) * 4426953379323312276024579850240000000000000 * 424987524415037978498359665623040000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo))))) = N3.frac (-63202422764428808044986008060641601537024311) (84997504883007595699671933124608000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (33202150344924842070184348876800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (141662508138345992832786555207680000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (2124937622075189892491798328115200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-21196631374065156951029434286465021992523527 : Int) * 141662508138345992832786555207680000000000000 + (-14898410743954977827888677975089487616532933 : Int) * 33202150344924842070184348876800000000000000) * (2124937622075189892491798328115200000000000000 : Int) = (-1580060569099494712284213963960103721769499723 : Int) * 33202150344924842070184348876800000000000000 * 141662508138345992832786555207680000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi))))) = N3.frac (-1580060569099494712284213963960103721769499723) (2124937622075189892491798328115200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-819237039516492403911998420796583 : Int) * 283325016276691985665573110415360 - (-562253765578773549497793878131691 : Int) * 354156270345864982081966388019200) * (1416625081383459928327865552076800 : Int) = (-465679330172101868159024292527877 : Int) * 354156270345864982081966388019200 * 283325016276691985665573110415360 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo))) = N3.frac (-465679330172101868159024292527877) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-327694815806274233060202202199901 : Int) * 1416625081383459928327865552076800 - (-2811268827897095032534941051845777 : Int) * 141662508138345992832786555207680) * (1416625081383459928327865552076800 : Int) = (-465679330165647298067080970153233 : Int) * 141662508138345992832786555207680 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi))) = N3.frac (-465679330165647298067080970153233) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (708312540691729964163932776038400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-465679330172101868159024292527877 : Int) * (708312540691729964163932776038400000000000000 : Int) = (-1038082392159511169626997800034016094025553 : Int) * 500000000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)))) = N3.frac (-1038082392159511169626997800034016094025553) (708312540691729964163932776038400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (708312540691729964163932776038400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-465679330165647298067080970153233 : Int) * (708312540691729964163932776038400000000000000 : Int) = (-1038082392145122780176837984394935052728237 : Int) * 500000000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)))) = N3.frac (-1038082392145122780176837984394935052728237) (708312540691729964163932776038400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (84997504883007595699671933124608000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (708312540691729964163932776038400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (1062468811037594946245899164057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-63202422764428808044986008060641601537024311 : Int) * 708312540691729964163932776038400000000000000 + (-1038082392159511169626997800034016094025553 : Int) * 84997504883007595699671933124608000000000000) * (1062468811037594946245899164057600000000000000 : Int) = (-791587408143599367316765597458071043353842217 : Int) * 84997504883007595699671933124608000000000000 * 708312540691729964163932776038400000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo))))) = N3.frac (-791587408143599367316765597458071043353842217) (1062468811037594946245899164057600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (2124937622075189892491798328115200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (708312540691729964163932776038400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (1062468811037594946245899164057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-1580060569099494712284213963960103721769499723 : Int) * 708312540691729964163932776038400000000000000 + (-1038082392145122780176837984394935052728237 : Int) * 2124937622075189892491798328115200000000000000) * (1062468811037594946245899164057600000000000000 : Int) = (-791587408137965040312372238956644263463842217 : Int) * 2124937622075189892491798328115200000000000000 * 708312540691729964163932776038400000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi))))) = N3.frac (-791587408137965040312372238956644263463842217) (1062468811037594946245899164057600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (70831254069172996416393277603840 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-181287657281995914331537765463771 : Int) * 141662508138345992832786555207680 - (-327694815806274233060202202199901 : Int) * 70831254069172996416393277603840) * (141662508138345992832786555207680 : Int) = (-34880498757717595602873328727641 : Int) * 70831254069172996416393277603840 * 141662508138345992832786555207680 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo))) = N3.frac (-34880498757717595602873328727641) (141662508138345992832786555207680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-1812876572761984790642954214044049 : Int) * 354156270345864982081966388019200 - (-819237039516492403911998420796583 : Int) * 708312540691729964163932776038400) * (708312540691729964163932776038400 : Int) = (-174402493728999982818957372450883 : Int) * 708312540691729964163932776038400 * 354156270345864982081966388019200 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi))) = N3.frac (-174402493728999982818957372450883) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (141662508138345992832786555207680 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-34880498757717595602873328727641 : Int) * (1 : Int) = (0 : Int) * 1 * 141662508138345992832786555207680 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-174402493728999982818957372450883 : Int) * (1 : Int) = (0 : Int) * 1 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (1062468811037594946245899164057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (1062468811037594946245899164057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-791587408143599367316765597458071043353842217 : Int) * 1 + (0 : Int) * 1062468811037594946245899164057600000000000000) * (1062468811037594946245899164057600000000000000 : Int) = (-791587408143599367316765597458071043353842217 : Int) * 1062468811037594946245899164057600000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo))))) = N3.frac (-791587408143599367316765597458071043353842217) (1062468811037594946245899164057600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (1062468811037594946245899164057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (1062468811037594946245899164057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-791587408137965040312372238956644263463842217 : Int) * 1 + (0 : Int) * 1062468811037594946245899164057600000000000000) * (1062468811037594946245899164057600000000000000 : Int) = (-791587408137965040312372238956644263463842217 : Int) * 1062468811037594946245899164057600000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi))))) = N3.frac (-791587408137965040312372238956644263463842217) (1062468811037594946245899164057600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (28332501627669198566557311041536 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((5000672724595590454846821837721 : Int) * 1416625081383459928327865552076800 - (638571157596492443794845317427881 : Int) * 28332501627669198566557311041536) * (1416625081383459928327865552076800 : Int) = (-388537521366712921052504225541831 : Int) * 28332501627669198566557311041536 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))) = N3.frac (-388537521366712921052504225541831) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (354156270345864982081966388019200 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((62508409260881874151008643268343 : Int) * 1416625081383459928327865552076800 - (638571157593265158748873656240559 : Int) * 354156270345864982081966388019200) * (1416625081383459928327865552076800 : Int) = (-388537520549737662144839083167187 : Int) * 354156270345864982081966388019200 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))) = N3.frac (-388537520549737662144839083167187) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-26682458998758934218423860088941 : Int) * 1416625081383459928327865552076800 - (393926931826590685742989381789761 : Int) * 283325016276691985665573110415360) * (708312540691729964163932776038400 : Int) = (-263669613410192678417554341117233 : Int) * 283325016276691985665573110415360 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo))) = N3.frac (-263669613410192678417554341117233) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-133412294960150494854387659257383 : Int) * 1416625081383459928327865552076800 - (393926931823363400697017720602439 : Int) * 1416625081383459928327865552076800) * (708312540691729964163932776038400 : Int) = (-263669613391756947775702689929911 : Int) * 1416625081383459928327865552076800 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi))) = N3.frac (-263669613391756947775702689929911) (708312540691729964163932776038400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-388537521366712921052504225541831 : Int) * 708312540691729964163932776038400 + (-263669613410192678417554341117233 : Int) * 1416625081383459928327865552076800) * (1416625081383459928327865552076800 : Int) = (-915876748187098277887612907776297 : Int) * 1416625081383459928327865552076800 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo)))) = N3.frac (-915876748187098277887612907776297) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-388537520549737662144839083167187 : Int) * 708312540691729964163932776038400 + (-263669613391756947775702689929911 : Int) * 1416625081383459928327865552076800) * (1416625081383459928327865552076800 : Int) = (-915876747333251557696244463027009 : Int) * 1416625081383459928327865552076800 * 708312540691729964163932776038400 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi)))) = N3.frac (-915876747333251557696244463027009) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (2110935868894249094021120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-5964096312109800000 : Int) * (157148464642155793327314923 : Int) * (2110935868894249094021120000000000000000 : Int) = (-4686242892129993340652909236171015772727 : Int) * 6442065029584500409 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G023082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-4686242892129993340652909236171015772727) (2110935868894249094021120000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (16887486951153992752168960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-5964096312109800000 : Int) * (1257187716482548928405104471 : Int) * (16887486951153992752168960000000000000000 : Int) = (-37489943117516554437651097449023457114579 : Int) * 6442065029584500409 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G023082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-37489943117516554437651097449023457114579) (16887486951153992752168960000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (708312540691729964163932776038400 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-481829666895278401532160140846989 : Int) * 1416625081383459928327865552076800 - (-133412294960150494854387659257383 : Int) * 708312540691729964163932776038400) * (283325016276691985665573110415360 : Int) = (-166049407766081261641986524487319 : Int) * 708312540691729964163932776038400 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo))) = N3.frac (-166049407766081261641986524487319) (283325016276691985665573110415360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (44269533793233122760245798502400 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-30114354180835409637098051265833 : Int) * 283325016276691985665573110415360 - (-26682458998758934218423860088941 : Int) * 44269533793233122760245798502400) * (1416625081383459928327865552076800 : Int) = (-830247038792938437295018340061951 : Int) * 44269533793233122760245798502400 * 283325016276691985665573110415360 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi))) = N3.frac (-830247038792938437295018340061951) (1416625081383459928327865552076800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (2110935868894249094021120000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (283325016276691985665573110415360 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (8646393318990844289110507520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-4686242892129993340652909236171015772727 : Int) * 283325016276691985665573110415360 + (-166049407766081261641986524487319 : Int) * 2110935868894249094021120000000000000000) * (8646393318990844289110507520000000000000000 : Int) = (-24262276660275819350572205772595463759386667 : Int) * 2110935868894249094021120000000000000000 * 283325016276691985665573110415360 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)))) = N3.frac (-24262276660275819350572205772595463759386667) (8646393318990844289110507520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (16887486951153992752168960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (8646393318990844289110507520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-37489943117516554437651097449023457114579 : Int) * 1416625081383459928327865552076800 + (-830247038792938437295018340061951 : Int) * 16887486951153992752168960000000000000000) * (8646393318990844289110507520000000000000000 : Int) = (-24262276650051156763770589067129691439148823 : Int) * 16887486951153992752168960000000000000000 * 1416625081383459928327865552076800 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)))) = N3.frac (-24262276650051156763770589067129691439148823) (8646393318990844289110507520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (8646393318990844289110507520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (8646393318990844289110507520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-24262276660275819350572205772595463759386667 : Int) * 1 + (0 : Int) * 8646393318990844289110507520000000000000000) * (8646393318990844289110507520000000000000000 : Int) = (-24262276660275819350572205772595463759386667 : Int) * 8646393318990844289110507520000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)))) + (0 : Rat)) = N3.frac (-24262276660275819350572205772595463759386667) (8646393318990844289110507520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (8646393318990844289110507520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (8646393318990844289110507520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-24262276650051156763770589067129691439148823 : Int) * 1 + (0 : Int) * 8646393318990844289110507520000000000000000) * (8646393318990844289110507520000000000000000 : Int) = (-24262276650051156763770589067129691439148823 : Int) * 8646393318990844289110507520000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)))) + (0 : Rat)) = N3.frac (-24262276650051156763770589067129691439148823) (8646393318990844289110507520000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (8646393318990844289110507520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (4323196659495422144555253760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-915876748187098277887612907776297 : Int) * 8646393318990844289110507520000000000000000 - (-24262276650051156763770589067129691439148823 : Int) * 1416625081383459928327865552076800) * (4323196659495422144555253760000000000000000 : Int) = (9336104303458506000636475845282689347504099 : Int) * 1416625081383459928327865552076800 * 8646393318990844289110507520000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)))) + (0 : Rat))) = N3.frac (9336104303458506000636475845282689347504099) (4323196659495422144555253760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (1416625081383459928327865552076800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (8646393318990844289110507520000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (4323196659495422144555253760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-915876747333251557696244463027009 : Int) * 8646393318990844289110507520000000000000000 - (-24262276660275819350572205772595463759386667 : Int) * 1416625081383459928327865552076800) * (4323196659495422144555253760000000000000000 : Int) = (9336104311176570693058794344345189765435521 : Int) * 1416625081383459928327865552076800 * 8646393318990844289110507520000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)))) + (0 : Rat))) = N3.frac (9336104311176570693058794344345189765435521) (4323196659495422144555253760000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (265617202759398736561474791014400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-12007092716238986407162092721869724331295623 : Int) * (265617202759398736561474791014400000000000000 : Int) = (-12007092716238986407162092721869724331295623 : Int) * 1 * 531234405518797473122949582028800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo)))))) = N3.frac (-12007092716238986407162092721869724331295623) (265617202759398736561474791014400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (531234405518797473122949582028800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (265617202759398736561474791014400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-12007092634794717524825211454437358882125511 : Int) * (265617202759398736561474791014400000000000000 : Int) = (-12007092634794717524825211454437358882125511 : Int) * 1 * 531234405518797473122949582028800000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi)))))) = N3.frac (-12007092634794717524825211454437358882125511) (265617202759398736561474791014400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (4323196659495422144555253760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (265617202759398736561474791014400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (6640430068984968414036869775360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((9336104303458506000636475845282689347504099 : Int) * 265617202759398736561474791014400000000000000 - (-12007092634794717524825211454437358882125511 : Int) * 4323196659495422144555253760000000000000000) * (6640430068984968414036869775360000000000000000 : Int) = (14640433525982133155098257184715144809819433839 : Int) * 4323196659495422144555253760000000000000000 * 265617202759398736561474791014400000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))))))) = N3.frac (14640433525982133155098257184715144809819433839) (6640430068984968414036869775360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (4323196659495422144555253760000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (265617202759398736561474791014400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (6640430068984968414036869775360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((9336104311176570693058794344345189765435521 : Int) * 265617202759398736561474791014400000000000000 - (-12007092716238986407162092721869724331295623 : Int) * 4323196659495422144555253760000000000000000) * (6640430068984968414036869775360000000000000000 : Int) = (14640433539873187244717360430960954587991350831 : Int) * 4323196659495422144555253760000000000000000 * 265617202759398736561474791014400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))))))) = N3.frac (14640433539873187244717360430960954587991350831) (6640430068984968414036869775360000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (6640430068984968414036869775360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (1062468811037594946245899164057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (8853906758646624552049159700480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((14640433525982133155098257184715144809819433839 : Int) * 1062468811037594946245899164057600000000000000 - (-791587408137965040312372238956644263463842217 : Int) * 6640430068984968414036869775360000000000000000) * (8853906758646624552049159700480000000000000000 : Int) = (26117139769125886209400778237592228608624596927 : Int) * 6640430068984968414036869775360000000000000000 * 1062468811037594946245899164057600000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)))))) = N3.frac (26117139769125886209400778237592228608624596927) (8853906758646624552049159700480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (6640430068984968414036869775360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (1062468811037594946245899164057600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (26561720275939873656147479101440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((14640433539873187244717360430960954587991350831 : Int) * 1062468811037594946245899164057600000000000000 - (-791587408143599367316765597458071043353842217 : Int) * 6640430068984968414036869775360000000000000000) * (26561720275939873656147479101440000000000000000 : Int) = (78351419363082733161788581660295594435811458749 : Int) * 6640430068984968414036869775360000000000000000 * 1062468811037594946245899164057600000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)))))) = N3.frac (78351419363082733161788581660295594435811458749) (26561720275939873656147479101440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (64285383659 : Int) * (274877906944 : Int) = (64285383659 : Int) * 1 * 549755813888 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G023082FS48.d.lo) = N3.frac (64285383659) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (32142692041 : Int) * (137438953472 : Int) = (32142692041 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G023082FS48.d.hi) = N3.frac (32142692041) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (8853906758646624552049159700480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (8853906758646624552049159700480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((26117139769125886209400778237592228608624596927 : Int) * 137438953472 - (32142692041 : Int) * 8853906758646624552049159700480000000000000000) * (8853906758646624552049159700480000000000000000 : Int) = (24046486645585584701067522789902228608624596927 : Int) * 8853906758646624552049159700480000000000000000 * 137438953472 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G023082FS48.d.hi)) = N3.frac (24046486645585584701067522789902228608624596927) (8853906758646624552049159700480000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (26561720275939873656147479101440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (26561720275939873656147479101440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((78351419363082733161788581660295594435811458749 : Int) * 274877906944 - (64285383659 : Int) * 26561720275939873656147479101440000000000000000) * (26561720275939873656147479101440000000000000000 : Int) = (72139460033336731249502470412330594435811458749 : Int) * 26561720275939873656147479101440000000000000000 * 274877906944 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G023082FS48.d.lo)) = N3.frac (72139460033336731249502470412330594435811458749) (26561720275939873656147479101440000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G023082D.lo = N3.frac (24046486645585584701067522789902228608624596927) (8853906758646624552049159700480000000000000000) := by simp only [q11EdgeS005G023082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G023082D.hi = N3.frac (72139460033336731249502470412330594435811458749) (26561720275939873656147479101440000000000000000) := by simp only [q11EdgeS005G023082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (8853906758646624552049159700480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (8853906758646624552049159700480000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (24046486645585584701067522789902228608624596927 : Int) * 8853906758646624552049159700480000000000000000 = (24046486645585584701067522789902228608624596927 : Int) * 8853906758646624552049159700480000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.lo)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G023082FS48.d.hi)) = q11EdgeS005G023082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (26561720275939873656147479101440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (26561720275939873656147479101440000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (72139460033336731249502470412330594435811458749 : Int) * 26561720275939873656147479101440000000000000000 = (72139460033336731249502470412330594435811458749 : Int) * 26561720275939873656147479101440000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E2.l.hi) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E2.a.hi)))) - (((q11EdgeS005G023082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * q11EdgeS005G023082E0.l.lo) + (q11EdgeS005G023082Yp * q11EdgeS005G023082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 0 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 5 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 6 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 7 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082PE.getD 8 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 0 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 1 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 2 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 4 dflt).l.hi) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G023082Xp * (q11EdgeS005G023082FE.getD 3 dflt).l.lo) + (q11EdgeS005G023082Yp * (q11EdgeS005G023082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G023082FS48.d.lo)) = q11EdgeS005G023082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G023082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G023082C q11LiteralS005G023082S = q11EdgeS005G023082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G023082C q11LiteralS005G023082S q11EdgeS005G023082X q11EdgeS005G023082Y q11EdgeS005G023082PE q11EdgeS005G023082FE q11EdgeS005G023082E0 q11EdgeS005G023082E2 q11LiteralS005G023082FS48 q11EdgeS005G023082W
    q11EdgeS005G023082X_exact q11EdgeS005G023082Y_exact q11EdgeS005G023082PE_exact q11EdgeS005G023082FE_exact q11EdgeS005G023082E0_exact q11EdgeS005G023082E2_exact q11LiteralS005G023082FS48_exact q11EdgeS005G023082WCore_exact
theorem q11EdgeS005G023082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G023082C q11LiteralS005G023082S = (q11EdgeS005G023082W, q11EdgeS005G023082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G023082C q11LiteralS005G023082S q11EdgeS005G023082X q11EdgeS005G023082Y q11EdgeS005G023082Xp q11EdgeS005G023082Yp q11EdgeS005G023082PE q11EdgeS005G023082FE q11EdgeS005G023082E0 q11EdgeS005G023082E2 q11LiteralS005G023082FS48 q11EdgeS005G023082W q11EdgeS005G023082D
    q11EdgeS005G023082X_exact q11EdgeS005G023082Y_exact q11EdgeS005G023082Xp_exact q11EdgeS005G023082Yp_exact q11EdgeS005G023082PE_exact q11EdgeS005G023082FE_exact q11EdgeS005G023082E0_exact q11EdgeS005G023082E2_exact q11LiteralS005G023082FS48_exact q11EdgeS005G023082WCore_exact q11EdgeS005G023082DCore_exact
def q11EdgeS005G023082TAtanMagnitude : Rat := ((2332823403 : Rat) / 1000000000)
def q11EdgeS005G023082TAtanReduced : Rat := ((1000000000 : Rat) / 2332823403)
def q11EdgeS005G023082TAtanRatio : Rat := ((-332823403 : Rat) / 5665646806)
def q11EdgeS005G023082TAtanDown : Rat := ((-64589836629 : Rat) / 1099511627776)
def q11EdgeS005G023082TAtanUp : Rat := ((-16147459157 : Rat) / 274877906944)
def q11EdgeS005G023082TAtanIndex : Nat := 2
theorem q11EdgeS005G023082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G023082T = q11EdgeS005G023082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G023082T = N3.frac (2332823403) (1000000000) := by simp only [q11LiteralS005G023082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (2332823403 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G023082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G023082TAtanMagnitude = N3.frac (2332823403) (1000000000) := by simp only [q11EdgeS005G023082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2332823403 : Int) * 1000000000 = (2332823403 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G023082T = q11EdgeS005G023082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G023082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G023082TAtanMagnitude = q11EdgeS005G023082TAtanReduced := by
  have hBridge1 : q11EdgeS005G023082TAtanMagnitude = N3.frac (2332823403) (1000000000) := by simp only [q11EdgeS005G023082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G023082TAtanReduced = N3.frac (1000000000) (2332823403) := by simp only [q11EdgeS005G023082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (2332823403 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G023082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (2332823403 : Int) = (1000000000 : Int) * 1 * (2332823403 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G023082TAtanMagnitude) = N3.frac (1000000000) (2332823403) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G023082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G023082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G023082TAtanMagnitude) = N3.frac (1000000000) (2332823403) := hBridge14.trans hBridge13
  have hInt16 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 2332823403 = (1000000000 : Int) * 2332823403 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G023082TAtanMagnitude) = q11EdgeS005G023082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G023082TAtanIndex_exact : atIdx q11EdgeS005G023082TAtanReduced = q11EdgeS005G023082TAtanIndex := by
  have hBridge1 : q11EdgeS005G023082TAtanReduced = N3.frac (1000000000) (2332823403) := by simp only [q11EdgeS005G023082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (2332823403 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 2332823403 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (2332823403 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 2332823403 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G023082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (2332823403 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (1000000000 : Int) * 8 < (5 : Int) * 2332823403 := by decide +kernel
  have hBridge37 : q11EdgeS005G023082TAtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge25] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_pos hBridge37, q11EdgeS005G023082TAtanIndex]
theorem q11EdgeS005G023082TAtanRatio_exact : (q11EdgeS005G023082TAtanReduced - (q11EdgeS005G023082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G023082TAtanReduced * ((q11EdgeS005G023082TAtanIndex : Rat) / 4)) = q11EdgeS005G023082TAtanRatio := by
  have hBridge1 : q11EdgeS005G023082TAtanReduced = N3.frac (1000000000) (2332823403) := by simp only [q11EdgeS005G023082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G023082TAtanRatio = N3.frac (-332823403) (5665646806) := by simp only [q11EdgeS005G023082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge5 : (q11EdgeS005G023082TAtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G023082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G023082TAtanIndex : Rat) = N3.frac (2) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G023082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4665646806 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 2 - (1 : Int) * 2332823403) * (4665646806 : Int) = (-332823403 : Int) * 2332823403 * 2 := by decide +kernel
  have hBridge18 : (q11EdgeS005G023082TAtanReduced - ((q11EdgeS005G023082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (-332823403) (4665646806) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (1 : Int) * (2332823403 : Int) = (500000000 : Int) * 2332823403 * 2 := by decide +kernel
  have hBridge23 : (q11EdgeS005G023082TAtanReduced * ((q11EdgeS005G023082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (500000000) (2332823403) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2332823403 + (500000000 : Int) * 1) * (2332823403 : Int) = (2832823403 : Int) * 1 * 2332823403 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G023082TAtanReduced * ((q11EdgeS005G023082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (2832823403) (2332823403) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4665646806 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2332823403 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (5665646806 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (2832823403 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (-332823403 : Int) * 2332823403 * (5665646806 : Int) = (-332823403 : Int) * 4665646806 * (2832823403 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G023082TAtanReduced - ((q11EdgeS005G023082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082TAtanReduced * ((q11EdgeS005G023082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (-332823403) (5665646806) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (5665646806 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (5665646806 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-332823403 : Int) * 5665646806 = (-332823403 : Int) * 5665646806 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G023082TAtanReduced - ((q11EdgeS005G023082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G023082TAtanReduced * ((q11EdgeS005G023082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G023082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G023082TAtanDown_exact : rdn q11EdgeS005G023082TAtanRatio = q11EdgeS005G023082TAtanDown := by
  have hBridge1 : q11EdgeS005G023082TAtanRatio = N3.frac (-332823403) (5665646806) := by simp only [q11EdgeS005G023082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (5665646806 : Nat) := by decide +kernel
  have hInt3 : (-64589836629 : Int) * 5665646806 ≤ (-332823403 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-332823403 : Int) * 1099511627776 < ((-64589836629 : Int)+1) * 5665646806 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G023082TAtanRatio * (1099511627776 : Rat)⌋ = (-64589836629 : Int) := N3.floor_mul (-64589836629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G023082TAtanRatio) = N3.frac (-64589836629) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (-64589836629 : Int) * 1099511627776 = (-64589836629 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G023082TAtanRatio) = q11EdgeS005G023082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G023082TAtanUp_exact : rup q11EdgeS005G023082TAtanRatio = q11EdgeS005G023082TAtanUp := by
  have hBridge1 : q11EdgeS005G023082TAtanRatio = N3.frac (-332823403) (5665646806) := by simp only [q11EdgeS005G023082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G023082TAtanRatio) = N3.frac (332823403) (5665646806) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-332823403) (5665646806))
  have hInt3 : 0 < (5665646806 : Nat) := by decide +kernel
  have hInt4 : (64589836628 : Int) * 5665646806 ≤ (332823403 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (332823403 : Int) * 1099511627776 < ((64589836628 : Int)+1) * 5665646806 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G023082TAtanRatio) * (1099511627776 : Rat)⌋ = (64589836628 : Int) := N3.floor_mul (64589836628 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G023082TAtanRatio) = N3.frac (-64589836628) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G023082TAtanUp = N3.frac (-16147459157) (274877906944) := by simp only [q11EdgeS005G023082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-64589836628 : Int) * 274877906944 = (-16147459157 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G023082TAtanRatio) = q11EdgeS005G023082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G023082TAtanH0 : Rat := ((993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G023082TAtanH1 : Rat := ((820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G023082TAtanH2 : Rat := ((135712777646367587584025158578757894556702229279808719768331823257876685477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G023082TAtanH3 : Rat := ((16033490293764024856636586662494817648868850519255 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G023082TAtanH4 : Rat := ((13260637392799072731015167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G023082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G023082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G023082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G023082TAtanP1 : Rat := ((4171846995760910083641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G023082TAtanP2 : Rat := ((17404307356039330917384793172976553615816881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G023082TAtanP3 : Rat := ((72608107356592190755499901512211690641833114662865738902249743721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G023082TAtanP4 : Rat := ((302909914543484765485518315127011154448425360606942123179489904986838088412816924568161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G023082TAtanP5 : Rat := ((1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G023082TAtanP6 : Rat := ((5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G023082TAtanH6_exact : hsum (-q11EdgeS005G023082TAtanDown ^ 2) 6 0 = q11EdgeS005G023082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G023082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G023082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G023082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G023082TAtanH5_exact : hsum (-q11EdgeS005G023082TAtanDown ^ 2) 5 1 = q11EdgeS005G023082TAtanH5 := by
  have hBridge1 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (-4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G023082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-4171846995760910083641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH6)) = q11EdgeS005G023082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G023082TAtanDown ^ 2) 5 0 q11EdgeS005G023082TAtanH6 q11EdgeS005G023082TAtanH5
    q11EdgeS005G023082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_62d5040926d31eb9 : q11EdgeS005G023082TAtanH4 = N3.frac (13260637392799072731015167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanH4_exact : hsum (-q11EdgeS005G023082TAtanDown ^ 2) 4 2 = q11EdgeS005G023082TAtanH4 := by
  have hBridge1 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (-4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G023082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-4171846995760910083641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4171846995760910083641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH5) = N3.frac (-4171846995760910083641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4171846995760910083641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260637392799072731015167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH5)) = N3.frac (13260637392799072731015167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082TAtanH4 = N3.frac (13260637392799072731015167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62d5040926d31eb9
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13260637392799072731015167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260637392799072731015167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH5)) = q11EdgeS005G023082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G023082TAtanDown ^ 2) 4 1 q11EdgeS005G023082TAtanH5 q11EdgeS005G023082TAtanH4
    q11EdgeS005G023082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_643e6430676f0dae : q11EdgeS005G023082TAtanH3 = N3.frac (16033490293764024856636586662494817648868850519255) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanH3_exact : hsum (-q11EdgeS005G023082TAtanDown ^ 2) 3 3 = q11EdgeS005G023082TAtanH3 := by
  have hBridge1 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (-4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082TAtanH4 = N3.frac (13260637392799072731015167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_62d5040926d31eb9
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-4171846995760910083641 : Int) * (13260637392799072731015167 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6146816696558177657706642483470795335201064783 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH4) = N3.frac (-6146816696558177657706642483470795335201064783) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6146816696558177657706642483470795335201064783 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16033490293764024856636586662494817648868850519255 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH4)) = N3.frac (16033490293764024856636586662494817648868850519255) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082TAtanH3 = N3.frac (16033490293764024856636586662494817648868850519255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_643e6430676f0dae
  have hInt23 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt24 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt25 : (16033490293764024856636586662494817648868850519255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16033490293764024856636586662494817648868850519255 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH4)) = q11EdgeS005G023082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G023082TAtanDown ^ 2) 3 2 q11EdgeS005G023082TAtanH4 q11EdgeS005G023082TAtanH3
    q11EdgeS005G023082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_597bc7a3a32ef4ba : q11EdgeS005G023082TAtanH2 = N3.frac (135712777646367587584025158578757894556702229279808719768331823257876685477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanH2_exact : hsum (-q11EdgeS005G023082TAtanDown ^ 2) 2 4 = q11EdgeS005G023082TAtanH2 := by
  have hBridge1 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (-4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082TAtanH3 = N3.frac (16033490293764024856636586662494817648868850519255) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_643e6430676f0dae
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt13 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (-4171846995760910083641 : Int) * (16033490293764024856636586662494817648868850519255 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-66889268313601158777749795689366232402806155922788001406370848331007455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH3) = N3.frac (-66889268313601158777749795689366232402806155922788001406370848331007455) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt19 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-66889268313601158777749795689366232402806155922788001406370848331007455 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135712777646367587584025158578757894556702229279808719768331823257876685477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH3)) = N3.frac (135712777646367587584025158578757894556702229279808719768331823257876685477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082TAtanH2 = N3.frac (135712777646367587584025158578757894556702229279808719768331823257876685477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_597bc7a3a32ef4ba
  have hInt23 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (135712777646367587584025158578757894556702229279808719768331823257876685477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135712777646367587584025158578757894556702229279808719768331823257876685477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH3)) = q11EdgeS005G023082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G023082TAtanDown ^ 2) 2 3 q11EdgeS005G023082TAtanH3 q11EdgeS005G023082TAtanH2
    q11EdgeS005G023082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_ebea68d825898dee : q11EdgeS005G023082TAtanH1 = N3.frac (820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanH1_exact : hsum (-q11EdgeS005G023082TAtanDown ^ 2) 1 5 = q11EdgeS005G023082TAtanH1 := by
  have hBridge1 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (-4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082TAtanH2 = N3.frac (135712777646367587584025158578757894556702229279808719768331823257876685477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_597bc7a3a32ef4ba
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-4171846995760910083641 : Int) * (135712777646367587584025158578757894556702229279808719768331823257876685477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-566172943710367013917864664009581569768516010563800373638742625172646458165975569473367919981757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH2) = N3.frac (-566172943710367013917864664009581569768516010563800373638742625172646458165975569473367919981757) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-566172943710367013917864664009581569768516010563800373638742625172646458165975569473367919981757 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH2)) = N3.frac (820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082TAtanH1 = N3.frac (820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebea68d825898dee
  have hInt23 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt24 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt25 : (820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH2)) = q11EdgeS005G023082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G023082TAtanDown ^ 2) 1 4 q11EdgeS005G023082TAtanH2 q11EdgeS005G023082TAtanH1
    q11EdgeS005G023082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_060c67730716adcd : q11EdgeS005G023082TAtanH0 = N3.frac (993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanH0_exact : hsum (-q11EdgeS005G023082TAtanDown ^ 2) 0 6 = q11EdgeS005G023082TAtanH0 := by
  have hBridge1 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (-4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G023082TAtanH1 = N3.frac (820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebea68d825898dee
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (-4171846995760910083641 : Int) * (820656489998419280680329762883248819412735693075619915308694791136036655051048685050420299710636489 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1141217770783866276433840657237933632787757874127975490720509638689497148480810568310144223633765527575675084647445525483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH1) = N3.frac (-1141217770783866276433840657237933632787757874127975490720509638689497148480810568310144223633765527575675084647445525483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1141217770783866276433840657237933632787757874127975490720509638689497148480810568310144223633765527575675084647445525483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH1)) = N3.frac (993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G023082TAtanH0 = N3.frac (993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_060c67730716adcd
  have hInt23 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt25 : (993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G023082TAtanDown ^ 2)) * q11EdgeS005G023082TAtanH1)) = q11EdgeS005G023082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G023082TAtanDown ^ 2) 0 5 q11EdgeS005G023082TAtanH1 q11EdgeS005G023082TAtanH0
    q11EdgeS005G023082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G023082TAtanP0_exact : (q11EdgeS005G023082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G023082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G023082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G023082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_cc4969cb7439d0c6 : q11EdgeS005G023082TAtanP1 = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanP1_exact : (q11EdgeS005G023082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G023082TAtanP1 := by
  have hBridge1 : q11EdgeS005G023082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G023082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge9 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (4171846995760910083641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G023082TAtanP0 * (q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G023082TAtanP1 = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc4969cb7439d0c6
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4171846995760910083641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4171846995760910083641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082TAtanP0 * (q11EdgeS005G023082TAtanDown ^ 2)) = q11EdgeS005G023082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082TAtanDown ^ 2) 0 q11EdgeS005G023082TAtanP0 q11EdgeS005G023082TAtanP1 q11EdgeS005G023082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7f4b80c769aef3f : q11EdgeS005G023082TAtanP2 = N3.frac (17404307356039330917384793172976553615816881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanP2_exact : (q11EdgeS005G023082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G023082TAtanP2 := by
  have hBridge1 : q11EdgeS005G023082TAtanP1 = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cc4969cb7439d0c6
  have hBridge2 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge9 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (4171846995760910083641 : Int) * (4171846995760910083641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17404307356039330917384793172976553615816881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G023082TAtanP1 * (q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (17404307356039330917384793172976553615816881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G023082TAtanP2 = N3.frac (17404307356039330917384793172976553615816881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7f4b80c769aef3f
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17404307356039330917384793172976553615816881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17404307356039330917384793172976553615816881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082TAtanP1 * (q11EdgeS005G023082TAtanDown ^ 2)) = q11EdgeS005G023082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082TAtanDown ^ 2) 1 q11EdgeS005G023082TAtanP1 q11EdgeS005G023082TAtanP2 q11EdgeS005G023082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_99bd6280fdc53e3d : q11EdgeS005G023082TAtanP3 = N3.frac (72608107356592190755499901512211690641833114662865738902249743721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanP3_exact : (q11EdgeS005G023082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G023082TAtanP3 := by
  have hBridge1 : q11EdgeS005G023082TAtanP2 = N3.frac (17404307356039330917384793172976553615816881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7f4b80c769aef3f
  have hBridge2 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge9 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (17404307356039330917384793172976553615816881 : Int) * (4171846995760910083641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (72608107356592190755499901512211690641833114662865738902249743721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G023082TAtanP2 * (q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (72608107356592190755499901512211690641833114662865738902249743721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G023082TAtanP3 = N3.frac (72608107356592190755499901512211690641833114662865738902249743721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99bd6280fdc53e3d
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72608107356592190755499901512211690641833114662865738902249743721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (72608107356592190755499901512211690641833114662865738902249743721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082TAtanP2 * (q11EdgeS005G023082TAtanDown ^ 2)) = q11EdgeS005G023082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082TAtanDown ^ 2) 2 q11EdgeS005G023082TAtanP2 q11EdgeS005G023082TAtanP3 q11EdgeS005G023082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_93f3962f93ae232e : q11EdgeS005G023082TAtanP4 = N3.frac (302909914543484765485518315127011154448425360606942123179489904986838088412816924568161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanP4_exact : (q11EdgeS005G023082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G023082TAtanP4 := by
  have hBridge1 : q11EdgeS005G023082TAtanP3 = N3.frac (72608107356592190755499901512211690641833114662865738902249743721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99bd6280fdc53e3d
  have hBridge2 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge9 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (72608107356592190755499901512211690641833114662865738902249743721 : Int) * (4171846995760910083641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (302909914543484765485518315127011154448425360606942123179489904986838088412816924568161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G023082TAtanP3 * (q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (302909914543484765485518315127011154448425360606942123179489904986838088412816924568161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G023082TAtanP4 = N3.frac (302909914543484765485518315127011154448425360606942123179489904986838088412816924568161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93f3962f93ae232e
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302909914543484765485518315127011154448425360606942123179489904986838088412816924568161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (302909914543484765485518315127011154448425360606942123179489904986838088412816924568161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082TAtanP3 * (q11EdgeS005G023082TAtanDown ^ 2)) = q11EdgeS005G023082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082TAtanDown ^ 2) 3 q11EdgeS005G023082TAtanP3 q11EdgeS005G023082TAtanP4 q11EdgeS005G023082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_610813c6eb85185e : q11EdgeS005G023082TAtanP5 = N3.frac (1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanP5_exact : (q11EdgeS005G023082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G023082TAtanP5 := by
  have hBridge1 : q11EdgeS005G023082TAtanP4 = N3.frac (302909914543484765485518315127011154448425360606942123179489904986838088412816924568161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_93f3962f93ae232e
  have hBridge2 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge9 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (302909914543484765485518315127011154448425360606942123179489904986838088412816924568161 : Int) * (4171846995760910083641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G023082TAtanP4 * (q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G023082TAtanP5 = N3.frac (1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_610813c6eb85185e
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082TAtanP4 * (q11EdgeS005G023082TAtanDown ^ 2)) = q11EdgeS005G023082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082TAtanDown ^ 2) 4 q11EdgeS005G023082TAtanP4 q11EdgeS005G023082TAtanP5 q11EdgeS005G023082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0a6a51ef33fa5cc : q11EdgeS005G023082TAtanP6 = N3.frac (5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanP6_exact : (q11EdgeS005G023082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G023082TAtanP6 := by
  have hBridge1 : q11EdgeS005G023082TAtanP5 = N3.frac (1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_610813c6eb85185e
  have hBridge2 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (-64589836629 : Int) * (-64589836629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4171846995760910083641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G023082TAtanDown ^ 2) = (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanDown) := pow_two q11EdgeS005G023082TAtanDown
  have hBridge9 : (q11EdgeS005G023082TAtanDown ^ 2) = N3.frac (4171846995760910083641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1263693816974430924130010454217279539154675676199554183085448723225927782155804719103145219535774774315554201 : Int) * (4171846995760910083641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G023082TAtanP5 * (q11EdgeS005G023082TAtanDown ^ 2)) = N3.frac (5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G023082TAtanP6 = N3.frac (5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0a6a51ef33fa5cc
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G023082TAtanP5 * (q11EdgeS005G023082TAtanDown ^ 2)) = q11EdgeS005G023082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G023082TAtanDown ^ 2) 5 q11EdgeS005G023082TAtanP5 q11EdgeS005G023082TAtanP6 q11EdgeS005G023082TAtanP5_exact hBridge19
def q11EdgeS005G023082TAtanSeries : QI := ⟨((-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869 : Rat) / (5005 * 2 ^ 520)), ((-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS005G023082TAtanShifted : QI := ⟨((663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107 : Rat) / (477313995361328125 * 2 ^ 520)), ((132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS005G023082TAtanPositive : QI := ⟨((382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239 : Rat) / (95462799072265625 * 2 ^ 520)), ((1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS005G023082TAtanValue : QI := ⟨((1281838581911 : Rat) / 1099511627776), ((1281838581913 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4fb9b82264099d91 : q11EdgeS005G023082TAtanSeries.lo = N3.frac (-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_f4514b61dbe5d7bc : q11EdgeS005G023082TAtanSeries.hi = N3.frac (-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G023082TAtanSeries_exact : atser q11EdgeS005G023082TAtanRatio = q11EdgeS005G023082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G023082TAtanRatio q11EdgeS005G023082TAtanDown q11EdgeS005G023082TAtanUp q11EdgeS005G023082TAtanH0 q11EdgeS005G023082TAtanP6 q11EdgeS005G023082TAtanSeries
    q11EdgeS005G023082TAtanDown_exact q11EdgeS005G023082TAtanUp_exact q11EdgeS005G023082TAtanH0_exact q11EdgeS005G023082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G023082TAtanSeries.lo = N3.frac (-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fb9b82264099d91
      have hBridge3 : q11EdgeS005G023082TAtanSeries.hi = N3.frac (-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4514b61dbe5d7bc
      have hBridge4 : q11EdgeS005G023082TAtanDown = N3.frac (-64589836629) (1099511627776) := by simp only [q11EdgeS005G023082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G023082TAtanUp = N3.frac (-16147459157) (274877906944) := by simp only [q11EdgeS005G023082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G023082TAtanH0 = N3.frac (993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_060c67730716adcd
      have hBridge7 : q11EdgeS005G023082TAtanP6 = N3.frac (5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0a6a51ef33fa5cc
      have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt9 : 0 < (1 : Int) := by decide +kernel
      have hInt10 : (-64589836629 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
      have hBridge11 : q11EdgeS005G023082TAtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
      have hBridge12 : (-q11EdgeS005G023082TAtanDown) = N3.frac (64589836629) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64589836629) (1099511627776))
      have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt15 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt16 : (-64589836629 : Int) * (993024985292675940741095040563921637984148972365123076949083342629459837328003049364103316789219299575247046124860339424277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-64139321568569066762706213856585826628954263016661535277619088851742042175532632845241255568492707388019015801519556858855539346442233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge17 : (q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanH0) = N3.frac (-64139321568569066762706213856585826628954263016661535277619088851742042175532632845241255568492707388019015801519556858855539346442233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt13 hInt14 hInt15 hInt16)
      have hInt18 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge19 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge20 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt18
      have hBridge21 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge20.trans hBridge19
      have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt25 : (64589836629 : Int) * (5271937253906417010637485882783085902374093135278365342257940090675133739513565907257274475275374026728283665917662240610178925841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (340513565948154366771821768312253362278815718849660013894616020434776334547907063878971523829848108173249721355191019486613546094528896429989 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge26 : ((-q11EdgeS005G023082TAtanDown) * q11EdgeS005G023082TAtanP6) = N3.frac (340513565948154366771821768312253362278815718849660013894616020434776334547907063878971523829848108173249721355191019486613546094528896429989) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge12 hBridge7).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
      have hInt27 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt29 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt30 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt31 : (340513565948154366771821768312253362278815718849660013894616020434776334547907063878971523829848108173249721355191019486613546094528896429989 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (340513565948154366771821768312253362278815718849660013894616020434776334547907063878971523829848108173249721355191019486613546094528896429989 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge32 : (((-q11EdgeS005G023082TAtanDown) * q11EdgeS005G023082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (340513565948154366771821768312253362278815718849660013894616020434776334547907063878971523829848108173249721355191019486613546094528896429989) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge21).trans (N3.div hInt27 hInt30 hInt28 hInt29 hInt31)
      have hInt33 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt34 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt35 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt36 : ((-64139321568569066762706213856585826628954263016661535277619088851742042175532632845241255568492707388019015801519556858855539346442233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (340513565948154366771821768312253362278815718849660013894616020434776334547907063878971523829848108173249721355191019486613546094528896429989 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : ((q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanH0) - (((-q11EdgeS005G023082TAtanDown) * q11EdgeS005G023082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge17 hBridge32).trans (N3.sub hInt33 hInt34 hInt35 hInt36)
      have hInt38 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
      have hInt39 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt40 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt41 : ((-64139321568569066762706213856585826628954263016661535277619088851742042175532632845241255568492707388019015801519556858855539346442233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (340513565948154366771821768312253362278815718849660013894616020434776334547907063878971523829848108173249721355191019486613546094528896429989 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1008015864658511954591238169505221435592526056331768272286849717531548032301308269539737261529091904513397045329366492700968468079112475244501469799618394757339 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge42 : ((q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanH0) + (((-q11EdgeS005G023082TAtanDown) * q11EdgeS005G023082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (-1008015864658511954591238169505221435592526056331768272286849717531548032301308269539737261529091904513397045329366492700968468079112475244501469799618394757339) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge32).trans (N3.add hInt38 hInt39 hInt40 hInt41)
      have hInt43 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt46 : ((-16147459157 : Int) * 1099511627776 - (-64589836629 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge47 : (q11EdgeS005G023082TAtanUp - q11EdgeS005G023082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt43 hInt44 hInt45 hInt46)
      have hInt48 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt50 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt51 : ((-1008015864658511954591238169505221435592526056331768272286849717531548032301308269539737261529091904513397045329366492700968468079112475244501469799618394757339 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge52 : (((q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanH0) + (((-q11EdgeS005G023082TAtanDown) * q11EdgeS005G023082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G023082TAtanUp - q11EdgeS005G023082TAtanDown)) = N3.frac (-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge42 hBridge47).trans (N3.add hInt48 hInt49 hInt50 hInt51)
      have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt55 : (-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge56 : ((q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanH0) - (((-q11EdgeS005G023082TAtanDown) * q11EdgeS005G023082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G023082TAtanSeries.lo := by simpa only [hBridge37, hBridge2] using N3.eq hInt53 hInt54 hInt55
      have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt59 : (-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge60 : (((q11EdgeS005G023082TAtanDown * q11EdgeS005G023082TAtanH0) + (((-q11EdgeS005G023082TAtanDown) * q11EdgeS005G023082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G023082TAtanUp - q11EdgeS005G023082TAtanDown)) = q11EdgeS005G023082TAtanSeries.hi := by simpa only [hBridge52, hBridge3] using N3.eq hInt57 hInt58 hInt59
      simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan]
      exact ⟨hBridge56, hBridge60⟩)
private theorem root158SharedFracBridge_e10e9c4438fbccca : q11EdgeS005G023082TAtanShifted.lo = N3.frac (663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_e7f021f6cbbbd7e1 : q11EdgeS005G023082TAtanShifted.hi = N3.frac (132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G023082TAtanShifted_exact : atanS q11EdgeS005G023082TAtanReduced = q11EdgeS005G023082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G023082TAtanReduced q11EdgeS005G023082TAtanRatio q11EdgeS005G023082TAtanIndex q11EdgeS005G023082TAtanSeries q11EdgeS005G023082TAtanShifted
    q11EdgeS005G023082TAtanIndex_exact q11EdgeS005G023082TAtanRatio_exact q11EdgeS005G023082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G023082TAtanShifted.lo = N3.frac (663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e10e9c4438fbccca
      have hBridge3 : q11EdgeS005G023082TAtanShifted.hi = N3.frac (132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7f021f6cbbbd7e1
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
      have hBridge22 : q11EdgeS005G023082TAtanSeries.lo = N3.frac (-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fb9b82264099d91
      have hBridge23 : q11EdgeS005G023082TAtanSeries.hi = N3.frac (-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f4514b61dbe5d7bc
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt27 : ((231823804500403058107 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1008015864658512216786683949584083849895287656766857226974953231769758731155644004317514863417531091321470394312409786103253911576197479936931962586868645848869 : Int) * 500000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107 : Int) * 500000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G023082TAtanSeries.lo) = N3.frac (663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
      have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt32 : ((92729521800161223243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1008015864642887603096906628387156541457411258971496538582811536921497951718383283986944334600389772467564268013711558910705827931520758126226631931660412426459 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G023082TAtanSeries.hi) = N3.frac (132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt35 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
      have hInt36 : (663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((463647609000806116214 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G023082TAtanSeries.lo) = q11EdgeS005G023082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt39 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
      have hInt40 : (132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((463647609000806116215 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G023082TAtanSeries.hi) = q11EdgeS005G023082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G023082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_b4cd13105a95cb10 : q11EdgeS005G023082TAtanPositive.lo = N3.frac (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b5a140a0d782f71 : q11EdgeS005G023082TAtanPositive.hi = N3.frac (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G023082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G023082TAtanPositive_exact : atanP q11EdgeS005G023082TAtanMagnitude = q11EdgeS005G023082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G023082TAtanMagnitude q11EdgeS005G023082TAtanReduced q11EdgeS005G023082TAtanShifted q11EdgeS005G023082TAtanPositive q11EdgeS005G023082TAtanReduced_exact q11EdgeS005G023082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G023082TAtanMagnitude = N3.frac (2332823403) (1000000000) := by simp only [q11EdgeS005G023082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082TAtanShifted.lo = N3.frac (663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e10e9c4438fbccca
  have hBridge3 : q11EdgeS005G023082TAtanShifted.hi = N3.frac (132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e7f021f6cbbbd7e1
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (2332823403 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G023082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (132695366027742600020316244652308299277245001908976701623390448773663547051504474373425040796791302959793547294323500591167532260047090987628040827815391498302002079112857809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082TAtanShifted.hi) = N3.frac (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (663476830137222920821971879032663078489036955980329114833264799497392842715229742135261957959481993817718610819356387193472437638437559253140430309599883409750465402564400107 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082TAtanShifted.lo) = N3.frac (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G023082TAtanPositive.lo = N3.frac (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4cd13105a95cb10
  have hBridge46 : q11EdgeS005G023082TAtanPositive.hi = N3.frac (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b5a140a0d782f71
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G023082TAtanShifted.hi) = q11EdgeS005G023082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G023082TAtanShifted.lo) = q11EdgeS005G023082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G023082TAtanValue_exact : atanI q11LiteralS005G023082T = q11EdgeS005G023082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G023082T q11EdgeS005G023082TAtanMagnitude q11EdgeS005G023082TAtanPositive q11EdgeS005G023082TAtanValue q11EdgeS005G023082TAtanMagnitude_exact q11EdgeS005G023082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G023082T = N3.frac (2332823403) (1000000000) := by simp only [q11LiteralS005G023082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G023082TAtanPositive.lo = N3.frac (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4cd13105a95cb10
  have hBridge3 : q11EdgeS005G023082TAtanPositive.hi = N3.frac (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b5a140a0d782f71
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (2332823403 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G023082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt10 : (1281838581911 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 250566420706015703133641742315350418536316034967071194182360152002116444487924629610034873751760749288759282446350233391813116381779176631073025780838849243786796942925758464 rfl
  have hInt11 : (382001811271379553979083058189144999765631282845066110774115825152394611930377784573432869152095082628799271061184345951282005861280288910307598549487162815997662803823720239 : Int) * 1099511627776 < ((1281838581911 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 77099979144388098054678546337092256600569833841839591244917313944306548532183293333780462490062256842044474634818529716209530998463951213565159830857688356213203057074241535 rfl
  have hBridge12 : (rdn q11EdgeS005G023082TAtanPositive.lo) = N3.frac (1281838581911) 1099511627776 := root129_rdn_cert (1281838581911 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt14 : ((1281838581913 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1252859607523444444876107195634044597328766567687199382504927455560232153116594419632557703059499089064144249708207282704976768389891062015456563332284431089444454360204443647 rfl
  have hInt15 : (1910009056358387849183216295170863511755052475006196014032688716853120721829863489247688166610452632198840864364228420672045346895228559314238332761418966357863813652410903573 : Int) * 1099511627776 ≤ (1281838581913 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 385472391728574561065494247628168778355662776357354544631459874171882811983945195086518978149615941589874535697636532835136468511324577207734364726198256910555545639795556352 rfl
  have hBridge16 : (rup q11EdgeS005G023082TAtanPositive.hi) = N3.frac (1281838581913) 1099511627776 := root129_rup_cert (1281838581913 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G023082TAtanValue.lo = N3.frac (1281838581911) (1099511627776) := by simp only [q11EdgeS005G023082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G023082TAtanValue.hi = N3.frac (1281838581913) (1099511627776) := by simp only [q11EdgeS005G023082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1281838581911 : Int) * 1099511627776 = (1281838581911 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G023082TAtanPositive.lo) = q11EdgeS005G023082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1281838581913 : Int) * 1099511627776 = (1281838581913 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G023082TAtanPositive.hi) = q11EdgeS005G023082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G023082T : QI := ⟨((1281838581911 : Rat) / 549755813888), ((1281838581913 : Rat) / 549755813888)⟩
theorem q11EdgeS005G023082T_exact : smul 2 (atanI q11LiteralS005G023082T) = q11EdgeS005G023082T := by
  exact q11TFromAtan082_exact q11LiteralS005G023082T q11EdgeS005G023082TAtanValue q11EdgeS005G023082T q11EdgeS005G023082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G023082TAtanValue.lo = N3.frac (1281838581911) (1099511627776) := by simp only [q11EdgeS005G023082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G023082TAtanValue.hi = N3.frac (1281838581913) (1099511627776) := by simp only [q11EdgeS005G023082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G023082T.lo = N3.frac (1281838581911) (549755813888) := by simp only [q11EdgeS005G023082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G023082T.hi = N3.frac (1281838581913) (549755813888) := by simp only [q11EdgeS005G023082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (1281838581911 : Int) * (549755813888 : Int) = (1281838581911 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G023082TAtanValue.lo) = N3.frac (1281838581911) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (1281838581911 : Int) * 549755813888 = (1281838581911 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G023082TAtanValue.lo) = q11EdgeS005G023082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (1281838581913 : Int) * (549755813888 : Int) = (1281838581913 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G023082TAtanValue.hi) = N3.frac (1281838581913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (1281838581913 : Int) * 549755813888 = (1281838581913 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G023082TAtanValue.hi) = q11EdgeS005G023082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
