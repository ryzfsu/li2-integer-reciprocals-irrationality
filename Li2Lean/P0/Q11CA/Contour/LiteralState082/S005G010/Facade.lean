/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.States48_48
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Globals082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges14_14
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges15_15
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges09_09
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges10_10
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges11_11
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges12_12
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges13_13
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges00_00
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges01_01
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges02_02
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges03_03
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges04_04
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges05_05
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges06_06
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges07_07
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G010.Edges08_08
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

def q11EdgeS005G010082PE : List EV := [q11EdgeS005G010082P00, q11EdgeS005G010082P01, q11EdgeS005G010082P02, q11EdgeS005G010082P03, q11EdgeS005G010082P04, q11EdgeS005G010082P05, q11EdgeS005G010082P06, q11EdgeS005G010082P07, q11EdgeS005G010082P08]
def q11EdgeS005G010082FE : List EV := [q11EdgeS005G010082F00, q11EdgeS005G010082F01, q11EdgeS005G010082F02, q11EdgeS005G010082F03, q11EdgeS005G010082F04]
theorem q11EdgeS005G010082PE_exact : q11PEdges q11EdgeS005G010082X q11EdgeS005G010082Y = q11EdgeS005G010082PE := by
  change [edge (q11EdgeS005G010082X - pinnedEdge 0) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X - pinnedEdge 1) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X - pinnedEdge 2) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X - pinnedEdge 3) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X - pinnedEdge 4) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X - pinnedEdge 5) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X - pinnedEdge 6) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X - pinnedEdge 7) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X - pinnedEdge 8) q11EdgeS005G010082Y] = q11EdgeS005G010082PE
  rw [q11EdgeS005G010082P00_exact, q11EdgeS005G010082P01_exact, q11EdgeS005G010082P02_exact, q11EdgeS005G010082P03_exact, q11EdgeS005G010082P04_exact, q11EdgeS005G010082P05_exact, q11EdgeS005G010082P06_exact, q11EdgeS005G010082P07_exact, q11EdgeS005G010082P08_exact]
  rfl
theorem q11EdgeS005G010082FE_exact : q11FEdges q11EdgeS005G010082X q11EdgeS005G010082Y = q11EdgeS005G010082FE := by
  change [edge (q11EdgeS005G010082X + frequencyEdge 0) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X + frequencyEdge 1) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X + frequencyEdge 2) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X + frequencyEdge 3) q11EdgeS005G010082Y, edge (q11EdgeS005G010082X + frequencyEdge 4) q11EdgeS005G010082Y] = q11EdgeS005G010082FE
  rw [q11EdgeS005G010082F00_exact, q11EdgeS005G010082F01_exact, q11EdgeS005G010082F02_exact, q11EdgeS005G010082F03_exact, q11EdgeS005G010082F04_exact]
  rfl
def q11EdgeS005G010082W : QI := ⟨((-414716298349442438242876259304774117856784616141339 : Rat) / 95586942078531433933045760000000000000000000000000), ((-19906382306941123218413038189476410670723803579271193 : Rat) / 4588173219769508828786196480000000000000000000000000)⟩
def q11EdgeS005G010082D : QI := ⟨((9554495469266798466505601068594191484531506533 : Rat) / 3132192918029318027118043463680000000000000000), ((9554495504139131824786688228678213934704752357 : Rat) / 3132192918029318027118043463680000000000000000)⟩
theorem q11EdgeS005G010082WCore_exact : q11WIcore q11EdgeS005G010082X q11EdgeS005G010082PE q11EdgeS005G010082FE q11EdgeS005G010082E0 q11EdgeS005G010082E2 q11LiteralS005G010082FS48 = q11EdgeS005G010082W := by
  exact q11WICore082_exact q11EdgeS005G010082X q11EdgeS005G010082PE q11EdgeS005G010082FE q11EdgeS005G010082E0 q11EdgeS005G010082E2 q11LiteralS005G010082FS48 q11EdgeGlobals082L11 q11EdgeGlobals082L2 q11EdgeGlobals082MLC q11EdgeS005G010082W
    q11EdgeGlobals082L11_eq q11EdgeGlobals082L2_eq q11EdgeGlobals082MLC_eq
    (by
      have hN3W0001 : q11EdgeS005G010082X = (Li2Lean.P0.Q11Data.N3.frac (11071493311381885841281) (11394851455513409845000)) := by unfold q11EdgeS005G010082X Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0002 : q11EdgeS005G010082P00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18665710127) (137438953472)), (Li2Lean.P0.Q11Data.N3.frac (37331420255) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0003 : q11EdgeS005G010082P01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (55899721681) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (55899721683) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0004 : q11EdgeS005G010082P02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (80474346737) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (20118586687) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0005 : q11EdgeS005G010082P03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3404966797) (68719476736)), (Li2Lean.P0.Q11Data.N3.frac (27239734425) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0006 : q11EdgeS005G010082P04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8170697853) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (32682791767) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0007 : q11EdgeS005G010082P05.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13710802789) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (13710802793) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P05 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0008 : q11EdgeS005G010082P06.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-3992528695) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-998132173) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P06 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0009 : q11EdgeS005G010082P07.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-5517721185) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (-11035442367) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P07 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0010 : q11EdgeS005G010082P08.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-329231701) (8589934592)), (Li2Lean.P0.Q11Data.N3.frac (-42141657503) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082P08 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0011 : q11EdgeS005G010082F00.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (526536784063) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (526536784067) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082F00 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0012 : q11EdgeS005G010082F01.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1426269549409) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1426269549415) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082F01 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0013 : q11EdgeS005G010082F02.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (2695416535689) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (2695416535695) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082F02 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0014 : q11EdgeS005G010082F03.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1063202970081) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (4252811880423) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082F03 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0015 : q11EdgeS005G010082F04.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3021278736027) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (6042557472063) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082F04 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0016 : q11EdgeS005G010082E0.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (61313174379) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (15328293595) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082E0 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0017 : q11EdgeS005G010082E2.g = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-271123990309) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-8472624697) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082E2 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      have hN3W0018 : q11LiteralS005G010082FS48.v = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-179514438495) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (-179514438411) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11LiteralS005G010082FS48 Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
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
      have hN3W0033 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0034 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0035 : ((18665710127 : Int) * (1099511627776) - (-42141657503) * (137438953472)) * (1099511627776) = (191467338519) * (137438953472) * (1099511627776) := by decide +kernel
      have hN3W0036 : (Li2Lean.P0.Q11Data.N3.frac (18665710127) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (-42141657503) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (191467338519) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0032  hN3W0033 hN3W0034 hN3W0035
      have hN3W0037 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0038 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0039 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0040 : ((37331420255 : Int) * (8589934592) - (-329231701) * (274877906944)) * (274877906944) = (47866834687) * (274877906944) * (8589934592) := by decide +kernel
      have hN3W0041 : (Li2Lean.P0.Q11Data.N3.frac (37331420255) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-329231701) (8589934592)) = (Li2Lean.P0.Q11Data.N3.frac (47866834687) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0037  hN3W0038 hN3W0039 hN3W0040
      have hN3W0042 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (191467338519) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (47866834687) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0036, hN3W0041]
      have hN3W0043 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0044 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0045 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0046 : ((61313174379 : Int) * (34359738368) - (-8472624697) * (274877906944)) * (274877906944) = (129094171955) * (274877906944) * (34359738368) := by decide +kernel
      have hN3W0047 : (Li2Lean.P0.Q11Data.N3.frac (61313174379) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-8472624697) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (129094171955) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0043  hN3W0044 hN3W0045 hN3W0046
      have hN3W0048 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0049 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0050 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0051 : ((15328293595 : Int) * (1099511627776) - (-271123990309) * (68719476736)) * (1099511627776) = (516376687829) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0052 : (Li2Lean.P0.Q11Data.N3.frac (15328293595) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (-271123990309) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (516376687829) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0048  hN3W0049 hN3W0050 hN3W0051
      have hN3W0053 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082E0.g q11EdgeS005G010082E2.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (129094171955) (274877906944)), (Li2Lean.P0.Q11Data.N3.frac (516376687829) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0016, hN3W0017]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0047, hN3W0052]
      have hN3W0054 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0055 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0056 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0057 : ((191467338519 : Int) * (274877906944) + (129094171955) * (1099511627776)) * (1099511627776) = (707844026339) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0058 : (Li2Lean.P0.Q11Data.N3.frac (191467338519) (1099511627776)) + (Li2Lean.P0.Q11Data.N3.frac (129094171955) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (707844026339) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0054  hN3W0055 hN3W0056 hN3W0057
      have hN3W0059 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0060 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0061 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0062 : ((47866834687 : Int) * (1099511627776) + (516376687829) * (274877906944)) * (1099511627776) = (707844026577) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0063 : (Li2Lean.P0.Q11Data.N3.frac (47866834687) (274877906944)) + (Li2Lean.P0.Q11Data.N3.frac (516376687829) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (707844026577) (1099511627776)) := Li2Lean.P0.Q11Data.N3.add hN3W0059  hN3W0060 hN3W0061 hN3W0062
      have hN3W0064 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082E0.g q11EdgeS005G010082E2.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (707844026339) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (707844026577) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0042, hN3W0053]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0058, hN3W0063]
      have hN3W0065 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0066 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0067 : (5974183879908214620815360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0068 : ((11071493311381885841281 : Int) * (1257187716482548928405104471)) * (5974183879908214620815360000000000000000000000000) = (13918945394188007097824409556611921839482529467351) * (11394851455513409845000) * (524288000000000000000000000) := by decide +kernel
      have hN3W0069 : (Li2Lean.P0.Q11Data.N3.frac (11071493311381885841281) (11394851455513409845000)) * (Li2Lean.P0.Q11Data.N3.frac (1257187716482548928405104471) (524288000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (13918945394188007097824409556611921839482529467351) (5974183879908214620815360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0065  hN3W0066 hN3W0067 hN3W0068
      have hN3W0070 : (11394851455513409845000 : Int) ≠ 0 := by decide +kernel
      have hN3W0071 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0072 : (746772984988526827601920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0073 : ((11071493311381885841281 : Int) * (157148464642155793327314923)) * (746772984988526827601920000000000000000000000000) = (1739868175179560648069152751337249678566680736363) * (11394851455513409845000) * (65536000000000000000000000) := by decide +kernel
      have hN3W0074 : (Li2Lean.P0.Q11Data.N3.frac (11071493311381885841281) (11394851455513409845000)) * (Li2Lean.P0.Q11Data.N3.frac (157148464642155793327314923) (65536000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1739868175179560648069152751337249678566680736363) (746772984988526827601920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0070  hN3W0071 hN3W0072 hN3W0073
      have hN3W0075 : (0 : Int) < 1 := by decide +kernel
      have hN3W0076 : (0 : Int) < (11394851455513409845000) := by decide +kernel
      have hN3W0077 : (0 : Int) * (11394851455513409845000) ≤ (11071493311381885841281) * 1 := by decide +kernel
      have hN3W0078 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (11071493311381885841281) (11394851455513409845000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0075 hN3W0076 hN3W0077
      have hN3W0079 : (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (13918945394188007097824409556611921839482529467351) (5974183879908214620815360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1739868175179560648069152751337249678566680736363) (746772984988526827601920000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0001, hN3W0019]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0078]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0069, hN3W0074]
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
      have hN3W0108 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0109 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0110 : ((526536784063 : Int) * (68719476736) - (15328293595) * (1099511627776)) * (1099511627776) = (281284086543) * (1099511627776) * (68719476736) := by decide +kernel
      have hN3W0111 : (Li2Lean.P0.Q11Data.N3.frac (526536784063) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (15328293595) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (281284086543) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0107  hN3W0108 hN3W0109 hN3W0110
      have hN3W0112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0113 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0114 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0115 : ((526536784067 : Int) * (274877906944) - (61313174379) * (1099511627776)) * (1099511627776) = (281284086551) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0116 : (Li2Lean.P0.Q11Data.N3.frac (526536784067) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (61313174379) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (281284086551) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0112  hN3W0113 hN3W0114 hN3W0115
      have hN3W0117 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (281284086543) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (281284086551) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0011, hN3W0016]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0111, hN3W0116]
      have hN3W0118 : (5974183879908214620815360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0119 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0120 : (5974183879908214620815360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0121 : ((13918945394188007097824409556611921839482529467351 : Int) * (1099511627776) + (281284086543) * (5974183879908214620815360000000000000000000000000)) * (5974183879908214620815360000000000000000000000000) = (15447299267897334552075702841903116755254013842351) * (5974183879908214620815360000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0122 : (Li2Lean.P0.Q11Data.N3.frac (13918945394188007097824409556611921839482529467351) (5974183879908214620815360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (281284086543) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (15447299267897334552075702841903116755254013842351) (5974183879908214620815360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0118  hN3W0119 hN3W0120 hN3W0121
      have hN3W0123 : (746772984988526827601920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0125 : (373386492494263413800960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0126 : ((1739868175179560648069152751337249678566680736363 : Int) * (1099511627776) + (281284086551) * (746772984988526827601920000000000000000000000000)) * (373386492494263413800960000000000000000000000000) = (965456204699330034218379084490964612461440954119) * (746772984988526827601920000000000000000000000000) * (1099511627776) := by decide +kernel
      have hN3W0127 : (Li2Lean.P0.Q11Data.N3.frac (1739868175179560648069152751337249678566680736363) (746772984988526827601920000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (281284086551) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (965456204699330034218379084490964612461440954119) (373386492494263413800960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0123  hN3W0124 hN3W0125 hN3W0126
      have hN3W0128 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15447299267897334552075702841903116755254013842351) (5974183879908214620815360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (965456204699330034218379084490964612461440954119) (373386492494263413800960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0079, hN3W0117]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0122, hN3W0127]
      have hN3W0129 : (5974183879908214620815360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0130 : (2000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0131 : (5974183879908214620815360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0132 : ((15447299267897334552075702841903116755254013842351 : Int) * (2000000000000000000000) + (1693147180559945309417) * (5974183879908214620815360000000000000000000000000)) * (5974183879908214620815360000000000000000000000000) = (20504885564103968794684480286951766797267136402351) * (5974183879908214620815360000000000000000000000000) * (2000000000000000000000) := by decide +kernel
      have hN3W0133 : (Li2Lean.P0.Q11Data.N3.frac (15447299267897334552075702841903116755254013842351) (5974183879908214620815360000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1693147180559945309417) (2000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (20504885564103968794684480286951766797267136402351) (5974183879908214620815360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0129  hN3W0130 hN3W0131 hN3W0132
      have hN3W0134 : (373386492494263413800960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0135 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0136 : (373386492494263413800960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0137 : ((965456204699330034218379084490964612461440954119 : Int) * (1000000000000000000000) + (846573590279972654709) * (373386492494263413800960000000000000000000000000)) * (373386492494263413800960000000000000000000000000) = (1281555348212244674381614368052752371794161594119) * (373386492494263413800960000000000000000000000000) * (1000000000000000000000) := by decide +kernel
      have hN3W0138 : (Li2Lean.P0.Q11Data.N3.frac (965456204699330034218379084490964612461440954119) (373386492494263413800960000000000000000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (846573590279972654709) (1000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1281555348212244674381614368052752371794161594119) (373386492494263413800960000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0134  hN3W0135 hN3W0136 hN3W0137
      have hN3W0139 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20504885564103968794684480286951766797267136402351) (5974183879908214620815360000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1281555348212244674381614368052752371794161594119) (373386492494263413800960000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0128, hN3W0106]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0133, hN3W0138]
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
      have hN3W0167 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0168 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0169 : ((18665710127 : Int) * (549755813888) - (55899721683) * (137438953472)) * (549755813888) = (18763118825) * (137438953472) * (549755813888) := by decide +kernel
      have hN3W0170 : (Li2Lean.P0.Q11Data.N3.frac (18665710127) (137438953472)) - (Li2Lean.P0.Q11Data.N3.frac (55899721683) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (18763118825) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0166  hN3W0167 hN3W0168 hN3W0169
      have hN3W0171 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0172 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0173 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0174 : ((37331420255 : Int) * (549755813888) - (55899721681) * (274877906944)) * (549755813888) = (18763118829) * (274877906944) * (549755813888) := by decide +kernel
      have hN3W0175 : (Li2Lean.P0.Q11Data.N3.frac (37331420255) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (55899721681) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (18763118829) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0171  hN3W0172 hN3W0173 hN3W0174
      have hN3W0176 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18763118825) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (18763118829) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0002, hN3W0003]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0170, hN3W0175]
      have hN3W0177 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0178 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0179 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0180 : ((7 : Int) * (18763118825)) * (2061584302080000000000) = (5253673271) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0181 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18763118825) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0177  hN3W0178 hN3W0179 hN3W0180
      have hN3W0182 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0183 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0184 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0185 : ((7 : Int) * (18763118829)) * (17179869184000000000000) = (43780610601) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0186 : (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18763118829) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0182  hN3W0183 hN3W0184 hN3W0185
      have hN3W0187 : (0 : Int) < 1 := by decide +kernel
      have hN3W0188 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0189 : (0 : Int) * (93750000000) ≤ (7) * 1 := by decide +kernel
      have hN3W0190 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (7) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0187 hN3W0188 hN3W0189
      have hN3W0191 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)), (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0165, hN3W0176]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0190]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0181, hN3W0186]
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
      have hN3W0219 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0220 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0221 : ((55899721681 : Int) * (274877906944) - (20118586687) * (549755813888)) * (549755813888) = (15662548307) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0222 : (Li2Lean.P0.Q11Data.N3.frac (55899721681) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (20118586687) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (15662548307) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0218  hN3W0219 hN3W0220 hN3W0221
      have hN3W0223 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0224 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0225 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0226 : ((55899721683 : Int) * (1099511627776) - (80474346737) * (549755813888)) * (1099511627776) = (31325096629) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0227 : (Li2Lean.P0.Q11Data.N3.frac (55899721683) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (80474346737) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (31325096629) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0223  hN3W0224 hN3W0225 hN3W0226
      have hN3W0228 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (15662548307) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (31325096629) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0003, hN3W0004]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0222, hN3W0227]
      have hN3W0229 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0230 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0231 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0232 : ((0 : Int) * (15662548307)) * (1) = (0) * (1) * (549755813888) := by decide +kernel
      have hN3W0233 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (15662548307) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0229  hN3W0230 hN3W0231 hN3W0232
      have hN3W0234 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0235 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0236 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0237 : ((0 : Int) * (31325096629)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0238 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (31325096629) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0234  hN3W0235 hN3W0236 hN3W0237
      have hN3W0239 : (0 : Int) < 1 := by decide +kernel
      have hN3W0240 : (0 : Int) < (1) := by decide +kernel
      have hN3W0241 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0242 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0239 hN3W0240 hN3W0241
      have hN3W0243 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0217, hN3W0228]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0242]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0233, hN3W0238]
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
      have hN3W0273 : ((80474346737 : Int) * (549755813888) - (27239734425) * (1099511627776)) * (1099511627776) = (25994877887) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0274 : (Li2Lean.P0.Q11Data.N3.frac (80474346737) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (27239734425) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (25994877887) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0270  hN3W0271 hN3W0272 hN3W0273
      have hN3W0275 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0276 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0277 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0278 : ((20118586687 : Int) * (68719476736) - (3404966797) * (274877906944)) * (274877906944) = (6498719499) * (274877906944) * (68719476736) := by decide +kernel
      have hN3W0279 : (Li2Lean.P0.Q11Data.N3.frac (20118586687) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (3404966797) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (6498719499) (274877906944)) := Li2Lean.P0.Q11Data.N3.sub hN3W0275  hN3W0276 hN3W0277 hN3W0278
      have hN3W0280 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (25994877887) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (6498719499) (274877906944))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0004, hN3W0005]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0274, hN3W0279]
      have hN3W0281 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0282 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0283 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0284 : ((4308106253 : Int) * (25994877887)) * (16492674416640000000000) = (111988695970956127411) * (15000000000) * (1099511627776) := by decide +kernel
      have hN3W0285 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (25994877887) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (111988695970956127411) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0281  hN3W0282 hN3W0283 hN3W0284
      have hN3W0286 : (15000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0287 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0288 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0289 : ((4308106253 : Int) * (6498719499)) * (1374389534720000000000) = (9332391370044975749) * (15000000000) * (274877906944) := by decide +kernel
      have hN3W0290 : (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) * (Li2Lean.P0.Q11Data.N3.frac (6498719499) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (9332391370044975749) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0286  hN3W0287 hN3W0288 hN3W0289
      have hN3W0291 : (0 : Int) < 1 := by decide +kernel
      have hN3W0292 : (0 : Int) < (15000000000) := by decide +kernel
      have hN3W0293 : (0 : Int) * (15000000000) ≤ (4308106253) * 1 := by decide +kernel
      have hN3W0294 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (4308106253) (15000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0291 hN3W0292 hN3W0293
      have hN3W0295 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (111988695970956127411) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (9332391370044975749) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0269, hN3W0280]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0294]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0285, hN3W0290]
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
      have hN3W0322 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0323 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0324 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0325 : ((3404966797 : Int) * (1099511627776) - (32682791767) * (68719476736)) * (1099511627776) = (21796676985) * (68719476736) * (1099511627776) := by decide +kernel
      have hN3W0326 : (Li2Lean.P0.Q11Data.N3.frac (3404966797) (68719476736)) - (Li2Lean.P0.Q11Data.N3.frac (32682791767) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (21796676985) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0322  hN3W0323 hN3W0324 hN3W0325
      have hN3W0327 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0328 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0329 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0330 : ((27239734425 : Int) * (274877906944) - (8170697853) * (549755813888)) * (549755813888) = (10898338719) * (549755813888) * (274877906944) := by decide +kernel
      have hN3W0331 : (Li2Lean.P0.Q11Data.N3.frac (27239734425) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (8170697853) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (10898338719) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0327  hN3W0328 hN3W0329 hN3W0330
      have hN3W0332 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (21796676985) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (10898338719) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0005, hN3W0006]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0326, hN3W0331]
      have hN3W0333 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0334 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0335 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0336 : ((206939134529 : Int) * (21796676985)) * (27487790694400000000000) = (300705698058938207671) * (375000000000) * (1099511627776) := by decide +kernel
      have hN3W0337 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (21796676985) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (300705698058938207671) (27487790694400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0333  hN3W0334 hN3W0335 hN3W0336
      have hN3W0338 : (375000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0339 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0340 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0341 : ((206939134529 : Int) * (10898338719)) * (68719476736000000000000) = (751764260771250176117) * (375000000000) * (549755813888) := by decide +kernel
      have hN3W0342 : (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) * (Li2Lean.P0.Q11Data.N3.frac (10898338719) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (751764260771250176117) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0338  hN3W0339 hN3W0340 hN3W0341
      have hN3W0343 : (0 : Int) < 1 := by decide +kernel
      have hN3W0344 : (0 : Int) < (375000000000) := by decide +kernel
      have hN3W0345 : (0 : Int) * (375000000000) ≤ (206939134529) * 1 := by decide +kernel
      have hN3W0346 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (206939134529) (375000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0343 hN3W0344 hN3W0345
      have hN3W0347 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (300705698058938207671) (27487790694400000000000)), (Li2Lean.P0.Q11Data.N3.frac (751764260771250176117) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0321, hN3W0332]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0346]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0337, hN3W0342]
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
      have hN3W0374 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0375 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0376 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0377 : ((8170697853 : Int) * (1099511627776) - (13710802793) * (274877906944)) * (1099511627776) = (18971988619) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0378 : (Li2Lean.P0.Q11Data.N3.frac (8170697853) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (13710802793) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (18971988619) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0374  hN3W0375 hN3W0376 hN3W0377
      have hN3W0379 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0380 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0381 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0382 : ((32682791767 : Int) * (1099511627776) - (13710802789) * (1099511627776)) * (549755813888) = (9485994489) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0383 : (Li2Lean.P0.Q11Data.N3.frac (32682791767) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (13710802789) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (9485994489) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0379  hN3W0380 hN3W0381 hN3W0382
      have hN3W0384 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18971988619) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (9485994489) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0006, hN3W0007]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0378, hN3W0383]
      have hN3W0385 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0386 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0387 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0388 : ((5217083837 : Int) * (18971988619)) * (8246337208320000000000) = (98978455179932851103) * (7500000000) * (1099511627776) := by decide +kernel
      have hN3W0389 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (18971988619) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (98978455179932851103) (8246337208320000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0385  hN3W0386 hN3W0387 hN3W0388
      have hN3W0390 : (7500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0391 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0392 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0393 : ((5217083837 : Int) * (9485994489)) * (1374389534720000000000) = (16496409508810991431) * (7500000000) * (549755813888) := by decide +kernel
      have hN3W0394 : (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) * (Li2Lean.P0.Q11Data.N3.frac (9485994489) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (16496409508810991431) (1374389534720000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0390  hN3W0391 hN3W0392 hN3W0393
      have hN3W0395 : (0 : Int) < 1 := by decide +kernel
      have hN3W0396 : (0 : Int) < (7500000000) := by decide +kernel
      have hN3W0397 : (0 : Int) * (7500000000) ≤ (5217083837) * 1 := by decide +kernel
      have hN3W0398 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (5217083837) (7500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0395 hN3W0396 hN3W0397
      have hN3W0399 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (98978455179932851103) (8246337208320000000000)), (Li2Lean.P0.Q11Data.N3.frac (16496409508810991431) (1374389534720000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0373, hN3W0384]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0398]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0389, hN3W0394]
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
      have hN3W0429 : ((13710802789 : Int) * (274877906944) - (-998132173) * (1099511627776)) * (1099511627776) = (17703331481) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0430 : (Li2Lean.P0.Q11Data.N3.frac (13710802789) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-998132173) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (17703331481) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0426  hN3W0427 hN3W0428 hN3W0429
      have hN3W0431 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0432 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0433 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0434 : ((13710802793 : Int) * (1099511627776) - (-3992528695) * (1099511627776)) * (34359738368) = (553229109) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0435 : (Li2Lean.P0.Q11Data.N3.frac (13710802793) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-3992528695) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (553229109) (34359738368)) := Li2Lean.P0.Q11Data.N3.sub hN3W0431  hN3W0432 hN3W0433 hN3W0434
      have hN3W0436 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (17703331481) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (553229109) (34359738368))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0007, hN3W0008]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0430, hN3W0435]
      have hN3W0437 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0438 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0439 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0440 : ((80414701531 : Int) * (17703331481)) * (103079215104000000000000) = (1423608117148971197411) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0441 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (17703331481) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1423608117148971197411) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0437  hN3W0438 hN3W0439 hN3W0440
      have hN3W0442 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0443 : (34359738368 : Int) ≠ 0 := by decide +kernel
      have hN3W0444 : (1073741824000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0445 : ((80414701531 : Int) * (553229109)) * (1073741824000000000000) = (14829251226165355293) * (93750000000) * (34359738368) := by decide +kernel
      have hN3W0446 : (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (553229109) (34359738368)) = (Li2Lean.P0.Q11Data.N3.frac (14829251226165355293) (1073741824000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0442  hN3W0443 hN3W0444 hN3W0445
      have hN3W0447 : (0 : Int) < 1 := by decide +kernel
      have hN3W0448 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0449 : (0 : Int) * (93750000000) ≤ (80414701531) * 1 := by decide +kernel
      have hN3W0450 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (80414701531) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0447 hN3W0448 hN3W0449
      have hN3W0451 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1423608117148971197411) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (14829251226165355293) (1073741824000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0425, hN3W0436]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0450]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0441, hN3W0446]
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
      have hN3W0481 : ((-3992528695 : Int) * (549755813888) - (-11035442367) * (1099511627776)) * (1099511627776) = (18078356039) * (1099511627776) * (549755813888) := by decide +kernel
      have hN3W0482 : (Li2Lean.P0.Q11Data.N3.frac (-3992528695) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (-11035442367) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (18078356039) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0478  hN3W0479 hN3W0480 hN3W0481
      have hN3W0483 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0484 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0485 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0486 : ((-998132173 : Int) * (274877906944) - (-5517721185) * (274877906944)) * (68719476736) = (1129897253) * (274877906944) * (274877906944) := by decide +kernel
      have hN3W0487 : (Li2Lean.P0.Q11Data.N3.frac (-998132173) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-5517721185) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1129897253) (68719476736)) := Li2Lean.P0.Q11Data.N3.sub hN3W0483  hN3W0484 hN3W0485 hN3W0486
      have hN3W0488 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (18078356039) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1129897253) (68719476736))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0008, hN3W0009]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0482, hN3W0487]
      have hN3W0489 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0490 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0491 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0492 : ((93749999999 : Int) * (18078356039)) * (103079215104000000000000) = (1694845878638171643961) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0493 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (18078356039) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1694845878638171643961) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0489  hN3W0490 hN3W0491 hN3W0492
      have hN3W0494 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0495 : (68719476736 : Int) ≠ 0 := by decide +kernel
      have hN3W0496 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0497 : ((93749999999 : Int) * (1129897253)) * (6442450944000000000000) = (105927867467620102747) * (93750000000) * (68719476736) := by decide +kernel
      have hN3W0498 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (1129897253) (68719476736)) = (Li2Lean.P0.Q11Data.N3.frac (105927867467620102747) (6442450944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0494  hN3W0495 hN3W0496 hN3W0497
      have hN3W0499 : (0 : Int) < 1 := by decide +kernel
      have hN3W0500 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0501 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0502 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0499 hN3W0500 hN3W0501
      have hN3W0503 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1694845878638171643961) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (105927867467620102747) (6442450944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0477, hN3W0488]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0502]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0493, hN3W0498]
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
      have hN3W0530 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0531 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0532 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0533 : ((-5517721185 : Int) * (1099511627776) - (-42141657503) * (274877906944)) * (1099511627776) = (20070772763) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0534 : (Li2Lean.P0.Q11Data.N3.frac (-5517721185) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (-42141657503) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (20070772763) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0530  hN3W0531 hN3W0532 hN3W0533
      have hN3W0535 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0536 : (8589934592 : Int) ≠ 0 := by decide +kernel
      have hN3W0537 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0538 : ((-11035442367 : Int) * (8589934592) - (-329231701) * (549755813888)) * (549755813888) = (10035386497) * (549755813888) * (8589934592) := by decide +kernel
      have hN3W0539 : (Li2Lean.P0.Q11Data.N3.frac (-11035442367) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (-329231701) (8589934592)) = (Li2Lean.P0.Q11Data.N3.frac (10035386497) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0535  hN3W0536 hN3W0537 hN3W0538
      have hN3W0540 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (20070772763) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (10035386497) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0009, hN3W0010]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0534, hN3W0539]
      have hN3W0541 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0542 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0543 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0544 : ((93749999999 : Int) * (20070772763)) * (103079215104000000000000) = (1881634946511179227237) * (93750000000) * (1099511627776) := by decide +kernel
      have hN3W0545 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (20070772763) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1881634946511179227237) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0541  hN3W0542 hN3W0543 hN3W0544
      have hN3W0546 : (93750000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0547 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0548 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0549 : ((93749999999 : Int) * (10035386497)) * (51539607552000000000000) = (940817484083714613503) * (93750000000) * (549755813888) := by decide +kernel
      have hN3W0550 : (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) * (Li2Lean.P0.Q11Data.N3.frac (10035386497) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (940817484083714613503) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0546  hN3W0547 hN3W0548 hN3W0549
      have hN3W0551 : (0 : Int) < 1 := by decide +kernel
      have hN3W0552 : (0 : Int) < (93750000000) := by decide +kernel
      have hN3W0553 : (0 : Int) * (93750000000) ≤ (93749999999) * 1 := by decide +kernel
      have hN3W0554 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (93749999999) (93750000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0551 hN3W0552 hN3W0553
      have hN3W0555 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1881634946511179227237) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (940817484083714613503) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0529, hN3W0540]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0554]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0545, hN3W0550]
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
      have hN3W0576 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0577 : ((1426269549409 : Int) * (1099511627776) - (526536784067) * (1099511627776)) * (549755813888) = (449866382671) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0578 : (Li2Lean.P0.Q11Data.N3.frac (1426269549409) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (526536784067) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (449866382671) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0574  hN3W0575 hN3W0576 hN3W0577
      have hN3W0579 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0580 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0581 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0582 : ((1426269549415 : Int) * (1099511627776) - (526536784063) * (1099511627776)) * (137438953472) = (112466595669) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0583 : (Li2Lean.P0.Q11Data.N3.frac (1426269549415) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (526536784063) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (112466595669) (137438953472)) := Li2Lean.P0.Q11Data.N3.sub hN3W0579  hN3W0580 hN3W0581 hN3W0582
      have hN3W0584 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (449866382671) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (112466595669) (137438953472))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0012, hN3W0011]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0578, hN3W0583]
      have hN3W0585 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0586 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0587 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0588 : ((145909140791 : Int) * (449866382671)) * (103079215104000000000000) = (65639617366280821632761) * (187500000000) * (549755813888) := by decide +kernel
      have hN3W0589 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (449866382671) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (65639617366280821632761) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0585  hN3W0586 hN3W0587 hN3W0588
      have hN3W0590 : (187500000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0591 : (137438953472 : Int) ≠ 0 := by decide +kernel
      have hN3W0592 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0593 : ((145909140791 : Int) * (112466595669)) * (8589934592000000000000) = (5469968113917530611393) * (187500000000) * (137438953472) := by decide +kernel
      have hN3W0594 : (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) * (Li2Lean.P0.Q11Data.N3.frac (112466595669) (137438953472)) = (Li2Lean.P0.Q11Data.N3.frac (5469968113917530611393) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0590  hN3W0591 hN3W0592 hN3W0593
      have hN3W0595 : (0 : Int) < 1 := by decide +kernel
      have hN3W0596 : (0 : Int) < (187500000000) := by decide +kernel
      have hN3W0597 : (0 : Int) * (187500000000) ≤ (145909140791) * 1 := by decide +kernel
      have hN3W0598 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (145909140791) (187500000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0595 hN3W0596 hN3W0597
      have hN3W0599 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (65639617366280821632761) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5469968113917530611393) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0573, hN3W0584]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0598]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0589, hN3W0594]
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
      have hN3W0621 : ((2695416535689 : Int) * (1099511627776) - (1426269549415) * (1099511627776)) * (549755813888) = (634573493137) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0622 : (Li2Lean.P0.Q11Data.N3.frac (2695416535689) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1426269549415) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (634573493137) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0618  hN3W0619 hN3W0620 hN3W0621
      have hN3W0623 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0624 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0625 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0626 : ((2695416535695 : Int) * (1099511627776) - (1426269549409) * (1099511627776)) * (549755813888) = (634573493143) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0627 : (Li2Lean.P0.Q11Data.N3.frac (2695416535695) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1426269549409) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (634573493143) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0623  hN3W0624 hN3W0625 hN3W0626
      have hN3W0628 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (634573493137) (549755813888)), (Li2Lean.P0.Q11Data.N3.frac (634573493143) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0013, hN3W0012]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0622, hN3W0627]
      have hN3W0629 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0630 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0631 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0632 : ((65207867581 : Int) * (634573493137)) * (164926744166400000000000) = (41379184310890108291597) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0633 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (634573493137) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (41379184310890108291597) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0629  hN3W0630 hN3W0631 hN3W0632
      have hN3W0634 : (300000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0635 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0636 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0637 : ((65207867581 : Int) * (634573493143)) * (164926744166400000000000) = (41379184311281355497083) * (300000000000) * (549755813888) := by decide +kernel
      have hN3W0638 : (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) * (Li2Lean.P0.Q11Data.N3.frac (634573493143) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (41379184311281355497083) (164926744166400000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0634  hN3W0635 hN3W0636 hN3W0637
      have hN3W0639 : (0 : Int) < 1 := by decide +kernel
      have hN3W0640 : (0 : Int) < (300000000000) := by decide +kernel
      have hN3W0641 : (0 : Int) * (300000000000) ≤ (65207867581) * 1 := by decide +kernel
      have hN3W0642 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (65207867581) (300000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0639 hN3W0640 hN3W0641
      have hN3W0643 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (41379184310890108291597) (164926744166400000000000)), (Li2Lean.P0.Q11Data.N3.frac (41379184311281355497083) (164926744166400000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0617, hN3W0628]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0642]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0633, hN3W0638]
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
      have hN3W0665 : ((1063202970081 : Int) * (1099511627776) - (2695416535695) * (274877906944)) * (1099511627776) = (1557395344629) * (274877906944) * (1099511627776) := by decide +kernel
      have hN3W0666 : (Li2Lean.P0.Q11Data.N3.frac (1063202970081) (274877906944)) - (Li2Lean.P0.Q11Data.N3.frac (2695416535695) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1557395344629) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0662  hN3W0663 hN3W0664 hN3W0665
      have hN3W0667 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0668 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0669 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0670 : ((4252811880423 : Int) * (1099511627776) - (2695416535689) * (1099511627776)) * (549755813888) = (778697672367) * (1099511627776) * (1099511627776) := by decide +kernel
      have hN3W0671 : (Li2Lean.P0.Q11Data.N3.frac (4252811880423) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (2695416535689) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (778697672367) (549755813888)) := Li2Lean.P0.Q11Data.N3.sub hN3W0667  hN3W0668 hN3W0669 hN3W0670
      have hN3W0672 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F03.g q11EdgeS005G010082F02.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1557395344629) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (778697672367) (549755813888))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0014, hN3W0013]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0666, hN3W0671]
      have hN3W0673 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0674 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0675 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0676 : ((2229178589 : Int) * (1557395344629)) * (549755813888000000000000) = (3471712356855242948481) * (500000000000) * (1099511627776) := by decide +kernel
      have hN3W0677 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (1557395344629) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (3471712356855242948481) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0673  hN3W0674 hN3W0675 hN3W0676
      have hN3W0678 : (500000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0679 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0680 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0681 : ((2229178589 : Int) * (778697672367)) * (274877906944000000000000) = (1735856178544653350163) * (500000000000) * (549755813888) := by decide +kernel
      have hN3W0682 : (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) * (Li2Lean.P0.Q11Data.N3.frac (778697672367) (549755813888)) = (Li2Lean.P0.Q11Data.N3.frac (1735856178544653350163) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0678  hN3W0679 hN3W0680 hN3W0681
      have hN3W0683 : (0 : Int) < 1 := by decide +kernel
      have hN3W0684 : (0 : Int) < (500000000000) := by decide +kernel
      have hN3W0685 : (0 : Int) * (500000000000) ≤ (2229178589) * 1 := by decide +kernel
      have hN3W0686 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2229178589) (500000000000)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0683 hN3W0684 hN3W0685
      have hN3W0687 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F03.g q11EdgeS005G010082F02.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (3471712356855242948481) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (1735856178544653350163) (274877906944000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0661, hN3W0672]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0686]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0677, hN3W0682]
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
      have hN3W0706 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hN3W0707 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0708 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0709 : ((3021278736027 : Int) * (1099511627776) - (4252811880423) * (549755813888)) * (1099511627776) = (1789745591631) * (549755813888) * (1099511627776) := by decide +kernel
      have hN3W0710 : (Li2Lean.P0.Q11Data.N3.frac (3021278736027) (549755813888)) - (Li2Lean.P0.Q11Data.N3.frac (4252811880423) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (1789745591631) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0706  hN3W0707 hN3W0708 hN3W0709
      have hN3W0711 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0712 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hN3W0713 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0714 : ((6042557472063 : Int) * (274877906944) - (1063202970081) * (1099511627776)) * (1099511627776) = (1789745591739) * (1099511627776) * (274877906944) := by decide +kernel
      have hN3W0715 : (Li2Lean.P0.Q11Data.N3.frac (6042557472063) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1063202970081) (274877906944)) = (Li2Lean.P0.Q11Data.N3.frac (1789745591739) (1099511627776)) := Li2Lean.P0.Q11Data.N3.sub hN3W0711  hN3W0712 hN3W0713 hN3W0714
      have hN3W0716 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F04.g q11EdgeS005G010082F03.g) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (1789745591631) (1099511627776)), (Li2Lean.P0.Q11Data.N3.frac (1789745591739) (1099511627776))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0015, hN3W0014]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0710, hN3W0715]
      have hN3W0717 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0718 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0719 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0720 : ((0 : Int) * (1789745591631)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0721 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1789745591631) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0717  hN3W0718 hN3W0719 hN3W0720
      have hN3W0722 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0723 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0724 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0725 : ((0 : Int) * (1789745591739)) * (1) = (0) * (1) * (1099511627776) := by decide +kernel
      have hN3W0726 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) * (Li2Lean.P0.Q11Data.N3.frac (1789745591739) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.mul hN3W0722  hN3W0723 hN3W0724 hN3W0725
      have hN3W0727 : (0 : Int) < 1 := by decide +kernel
      have hN3W0728 : (0 : Int) < (1) := by decide +kernel
      have hN3W0729 : (0 : Int) * (1) ≤ (0) * 1 := by decide +kernel
      have hN3W0730 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0727 hN3W0728 hN3W0729
      have hN3W0731 : (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F04.g q11EdgeS005G010082F03.g)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0705, hN3W0716]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0730]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0721, hN3W0726]
      have hN3W0732 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0733 : (373386492494263413800960000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0734 : (746772984988526827601920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0735 : ((707844026339 : Int) * (373386492494263413800960000000000000000000000000) - (1281555348212244674381614368052752371794161594119) * (1099511627776)) * (746772984988526827601920000000000000000000000000) = (-2082352891684690650034435955023411027920598578863) * (1099511627776) * (373386492494263413800960000000000000000000000000) := by decide +kernel
      have hN3W0736 : (Li2Lean.P0.Q11Data.N3.frac (707844026339) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (1281555348212244674381614368052752371794161594119) (373386492494263413800960000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-2082352891684690650034435955023411027920598578863) (746772984988526827601920000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0732  hN3W0733 hN3W0734 hN3W0735
      have hN3W0737 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0738 : (5974183879908214620815360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0739 : (5974183879908214620815360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0740 : ((707844026577 : Int) * (5974183879908214620815360000000000000000000000000) - (20504885564103968794684480286951766797267136402351) * (1099511627776)) * (5974183879908214620815360000000000000000000000000) = (-16658823124892408921340023876274333783351120777351) * (1099511627776) * (5974183879908214620815360000000000000000000000000) := by decide +kernel
      have hN3W0741 : (Li2Lean.P0.Q11Data.N3.frac (707844026577) (1099511627776)) - (Li2Lean.P0.Q11Data.N3.frac (20504885564103968794684480286951766797267136402351) (5974183879908214620815360000000000000000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-16658823124892408921340023876274333783351120777351) (5974183879908214620815360000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0737  hN3W0738 hN3W0739 hN3W0740
      have hN3W0742 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082E0.g q11EdgeS005G010082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-2082352891684690650034435955023411027920598578863) (746772984988526827601920000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-16658823124892408921340023876274333783351120777351) (5974183879908214620815360000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0064, hN3W0139]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0736, hN3W0741]
      have hN3W0743 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0744 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0743]; rfl
      have hN3W0745 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0746 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0747 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0748 : ((0 : Int) * (2061584302080000000000) + (5253673271) * (1)) * (2061584302080000000000) = (5253673271) * (1) * (2061584302080000000000) := by decide +kernel
      have hN3W0749 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0745  hN3W0746 hN3W0747 hN3W0748
      have hN3W0750 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0751 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0752 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0753 : ((0 : Int) * (17179869184000000000000) + (43780610601) * (1)) * (17179869184000000000000) = (43780610601) * (1) * (17179869184000000000000) := by decide +kernel
      have hN3W0754 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0750  hN3W0751 hN3W0752 hN3W0753
      have hN3W0755 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)), (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0744, hN3W0191]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0749, hN3W0754]
      have hN3W0756 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0757 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0758 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0759 : ((5253673271 : Int) * (1) + (0) * (2061584302080000000000)) * (2061584302080000000000) = (5253673271) * (2061584302080000000000) * (1) := by decide +kernel
      have hN3W0760 : (Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0756  hN3W0757 hN3W0758 hN3W0759
      have hN3W0761 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0762 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0763 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0764 : ((43780610601 : Int) * (1) + (0) * (17179869184000000000000)) * (17179869184000000000000) = (43780610601) * (17179869184000000000000) * (1) := by decide +kernel
      have hN3W0765 : (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0761  hN3W0762 hN3W0763 hN3W0764
      have hN3W0766 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)), (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0755, hN3W0243]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0760, hN3W0765]
      have hN3W0767 : (2061584302080000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0768 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0769 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0770 : ((5253673271 : Int) * (16492674416640000000000) + (111988695970956127411) * (2061584302080000000000)) * (16492674416640000000000) = (111988696012985513579) * (2061584302080000000000) * (16492674416640000000000) := by decide +kernel
      have hN3W0771 : (Li2Lean.P0.Q11Data.N3.frac (5253673271) (2061584302080000000000)) + (Li2Lean.P0.Q11Data.N3.frac (111988695970956127411) (16492674416640000000000)) = (Li2Lean.P0.Q11Data.N3.frac (111988696012985513579) (16492674416640000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0767  hN3W0768 hN3W0769 hN3W0770
      have hN3W0772 : (17179869184000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0773 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0774 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0775 : ((43780610601 : Int) * (1374389534720000000000) + (9332391370044975749) * (17179869184000000000000)) * (34359738368000000000000) = (233309784338685614927) * (17179869184000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0776 : (Li2Lean.P0.Q11Data.N3.frac (43780610601) (17179869184000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (9332391370044975749) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (233309784338685614927) (34359738368000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0772  hN3W0773 hN3W0774 hN3W0775
      have hN3W0777 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (111988696012985513579) (16492674416640000000000)), (Li2Lean.P0.Q11Data.N3.frac (233309784338685614927) (34359738368000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0766, hN3W0295]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0771, hN3W0776]
      have hN3W0778 : (16492674416640000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0779 : (27487790694400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0780 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0781 : ((111988696012985513579 : Int) * (27487790694400000000000) + (300705698058938207671) * (16492674416640000000000)) * (20615843020800000000000) = (365515143560435547727) * (16492674416640000000000) * (27487790694400000000000) := by decide +kernel
      have hN3W0782 : (Li2Lean.P0.Q11Data.N3.frac (111988696012985513579) (16492674416640000000000)) + (Li2Lean.P0.Q11Data.N3.frac (300705698058938207671) (27487790694400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (365515143560435547727) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0778  hN3W0779 hN3W0780 hN3W0781
      have hN3W0783 : (34359738368000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0784 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0785 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0786 : ((233309784338685614927 : Int) * (68719476736000000000000) + (751764260771250176117) * (34359738368000000000000)) * (68719476736000000000000) = (1218383829448621405971) * (34359738368000000000000) * (68719476736000000000000) := by decide +kernel
      have hN3W0787 : (Li2Lean.P0.Q11Data.N3.frac (233309784338685614927) (34359738368000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (751764260771250176117) (68719476736000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (1218383829448621405971) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0783  hN3W0784 hN3W0785 hN3W0786
      have hN3W0788 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (365515143560435547727) (20615843020800000000000)), (Li2Lean.P0.Q11Data.N3.frac (1218383829448621405971) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0777, hN3W0347]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0782, hN3W0787]
      have hN3W0789 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0790 : (8246337208320000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0791 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0792 : ((365515143560435547727 : Int) * (8246337208320000000000) + (98978455179932851103) * (20615843020800000000000)) * (13743895347200000000000) = (408640854340178450323) * (20615843020800000000000) * (8246337208320000000000) := by decide +kernel
      have hN3W0793 : (Li2Lean.P0.Q11Data.N3.frac (365515143560435547727) (20615843020800000000000)) + (Li2Lean.P0.Q11Data.N3.frac (98978455179932851103) (8246337208320000000000)) = (Li2Lean.P0.Q11Data.N3.frac (408640854340178450323) (13743895347200000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0789  hN3W0790 hN3W0791 hN3W0792
      have hN3W0794 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0795 : (1374389534720000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0796 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0797 : ((1218383829448621405971 : Int) * (1374389534720000000000) + (16496409508810991431) * (68719476736000000000000)) * (68719476736000000000000) = (2043204304889170977521) * (68719476736000000000000) * (1374389534720000000000) := by decide +kernel
      have hN3W0798 : (Li2Lean.P0.Q11Data.N3.frac (1218383829448621405971) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (16496409508810991431) (1374389534720000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2043204304889170977521) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0794  hN3W0795 hN3W0796 hN3W0797
      have hN3W0799 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (408640854340178450323) (13743895347200000000000)), (Li2Lean.P0.Q11Data.N3.frac (2043204304889170977521) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0788, hN3W0399]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0793, hN3W0798]
      have hN3W0800 : (13743895347200000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0801 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0802 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0803 : ((408640854340178450323 : Int) * (103079215104000000000000) + (1423608117148971197411) * (13743895347200000000000)) * (206158430208000000000000) = (8976829049400619149667) * (13743895347200000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0804 : (Li2Lean.P0.Q11Data.N3.frac (408640854340178450323) (13743895347200000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1423608117148971197411) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (8976829049400619149667) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0800  hN3W0801 hN3W0802 hN3W0803
      have hN3W0805 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0806 : (1073741824000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0807 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0808 : ((2043204304889170977521 : Int) * (1073741824000000000000) + (14829251226165355293) * (68719476736000000000000)) * (68719476736000000000000) = (2992276383363753716273) * (68719476736000000000000) * (1073741824000000000000) := by decide +kernel
      have hN3W0809 : (Li2Lean.P0.Q11Data.N3.frac (2043204304889170977521) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (14829251226165355293) (1073741824000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (2992276383363753716273) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0805  hN3W0806 hN3W0807 hN3W0808
      have hN3W0810 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (8976829049400619149667) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (2992276383363753716273) (68719476736000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0799, hN3W0451]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0804, hN3W0809]
      have hN3W0811 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0812 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0813 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0814 : ((8976829049400619149667 : Int) * (103079215104000000000000) + (1694845878638171643961) * (206158430208000000000000)) * (68719476736000000000000) = (4122173602225654145863) * (206158430208000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0815 : (Li2Lean.P0.Q11Data.N3.frac (8976829049400619149667) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1694845878638171643961) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (4122173602225654145863) (68719476736000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0811  hN3W0812 hN3W0813 hN3W0814
      have hN3W0816 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0817 : (6442450944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0818 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0819 : ((2992276383363753716273 : Int) * (6442450944000000000000) + (105927867467620102747) * (68719476736000000000000)) * (206158430208000000000000) = (12366520909055104436723) * (68719476736000000000000) * (6442450944000000000000) := by decide +kernel
      have hN3W0820 : (Li2Lean.P0.Q11Data.N3.frac (2992276383363753716273) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (105927867467620102747) (6442450944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12366520909055104436723) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0816  hN3W0817 hN3W0818 hN3W0819
      have hN3W0821 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (4122173602225654145863) (68719476736000000000000)), (Li2Lean.P0.Q11Data.N3.frac (12366520909055104436723) (206158430208000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0810, hN3W0503]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0815, hN3W0820]
      have hN3W0822 : (68719476736000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0823 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0824 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0825 : ((4122173602225654145863 : Int) * (103079215104000000000000) + (1881634946511179227237) * (68719476736000000000000)) * (206158430208000000000000) = (16129790699699320892063) * (68719476736000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0826 : (Li2Lean.P0.Q11Data.N3.frac (4122173602225654145863) (68719476736000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1881634946511179227237) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16129790699699320892063) (206158430208000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0822  hN3W0823 hN3W0824 hN3W0825
      have hN3W0827 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0828 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0829 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0830 : ((12366520909055104436723 : Int) * (51539607552000000000000) + (940817484083714613503) * (206158430208000000000000)) * (41231686041600000000000) = (3225958169077992578147) * (206158430208000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0831 : (Li2Lean.P0.Q11Data.N3.frac (12366520909055104436723) (206158430208000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (940817484083714613503) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3225958169077992578147) (41231686041600000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0827  hN3W0828 hN3W0829 hN3W0830
      have hN3W0832 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16129790699699320892063) (206158430208000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3225958169077992578147) (41231686041600000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0821, hN3W0555]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0826, hN3W0831]
      have hN3W0833 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0834 : (206158430208000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0835 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0836 : ((2 : Int) * (16129790699699320892063)) * (103079215104000000000000) = (16129790699699320892063) * (1) * (206158430208000000000000) := by decide +kernel
      have hN3W0837 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (16129790699699320892063) (206158430208000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (16129790699699320892063) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0833  hN3W0834 hN3W0835 hN3W0836
      have hN3W0838 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0839 : (41231686041600000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0840 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0841 : ((2 : Int) * (3225958169077992578147)) * (20615843020800000000000) = (3225958169077992578147) * (1) * (41231686041600000000000) := by decide +kernel
      have hN3W0842 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (3225958169077992578147) (41231686041600000000000)) = (Li2Lean.P0.Q11Data.N3.frac (3225958169077992578147) (20615843020800000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0838  hN3W0839 hN3W0840 hN3W0841
      have hN3W0843 : (0 : Int) < 1 := by decide +kernel
      have hN3W0844 : (0 : Int) < (1) := by decide +kernel
      have hN3W0845 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0846 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0843 hN3W0844 hN3W0845
      have hN3W0847 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (16129790699699320892063) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (3225958169077992578147) (20615843020800000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0832]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0846]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0837, hN3W0842]
      have hN3W0848 : (746772984988526827601920000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0849 : (20615843020800000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0850 : (286760826235594301799137280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0851 : ((-2082352891684690650034435955023411027920598578863 : Int) * (20615843020800000000000) - (3225958169077992578147) * (746772984988526827601920000000000000000000000000)) * (286760826235594301799137280000000000000000000000000) = (-844495720048454093428092010386634612135102383580267) * (746772984988526827601920000000000000000000000000) * (20615843020800000000000) := by decide +kernel
      have hN3W0852 : (Li2Lean.P0.Q11Data.N3.frac (-2082352891684690650034435955023411027920598578863) (746772984988526827601920000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (3225958169077992578147) (20615843020800000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-844495720048454093428092010386634612135102383580267) (286760826235594301799137280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0848  hN3W0849 hN3W0850 hN3W0851
      have hN3W0853 : (5974183879908214620815360000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0854 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0855 : (286760826235594301799137280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0856 : ((-16658823124892408921340023876274333783351120777351 : Int) * (103079215104000000000000) - (16129790699699320892063) * (5974183879908214620815360000000000000000000000000)) * (286760826235594301799137280000000000000000000000000) = (-844495719231064990546696889075685679452473670359723) * (5974183879908214620815360000000000000000000000000) * (103079215104000000000000) := by decide +kernel
      have hN3W0857 : (Li2Lean.P0.Q11Data.N3.frac (-16658823124892408921340023876274333783351120777351) (5974183879908214620815360000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (16129790699699320892063) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-844495719231064990546696889075685679452473670359723) (286760826235594301799137280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0853  hN3W0854 hN3W0855 hN3W0856
      have hN3W0858 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082E0.g q11EdgeS005G010082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g))))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-844495720048454093428092010386634612135102383580267) (286760826235594301799137280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-844495719231064990546696889075685679452473670359723) (286760826235594301799137280000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0742, hN3W0847]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0852, hN3W0857]
      have hN3W0859 : (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) := Li2Lean.P0.Q11Data.N3.ofInt (0)
      have hN3W0860 : (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (0) (1)), (Li2Lean.P0.Q11Data.N3.frac (0) (1))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0859]; rfl
      have hN3W0861 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0862 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0863 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0864 : ((0 : Int) * (103079215104000000000000) + (65639617366280821632761) * (1)) * (103079215104000000000000) = (65639617366280821632761) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0865 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (65639617366280821632761) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (65639617366280821632761) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0861  hN3W0862 hN3W0863 hN3W0864
      have hN3W0866 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0867 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0868 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0869 : ((0 : Int) * (8589934592000000000000) + (5469968113917530611393) * (1)) * (8589934592000000000000) = (5469968113917530611393) * (1) * (8589934592000000000000) := by decide +kernel
      have hN3W0870 : (Li2Lean.P0.Q11Data.N3.frac (0) (1)) + (Li2Lean.P0.Q11Data.N3.frac (5469968113917530611393) (8589934592000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (5469968113917530611393) (8589934592000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0866  hN3W0867 hN3W0868 hN3W0869
      have hN3W0871 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (65639617366280821632761) (103079215104000000000000)), (Li2Lean.P0.Q11Data.N3.frac (5469968113917530611393) (8589934592000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0860, hN3W0599]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0865, hN3W0870]
      have hN3W0872 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0873 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0874 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0875 : ((65639617366280821632761 : Int) * (164926744166400000000000) + (41379184310890108291597) * (103079215104000000000000)) * (274877906944000000000000) = (244004286828232371506691) * (103079215104000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0876 : (Li2Lean.P0.Q11Data.N3.frac (65639617366280821632761) (103079215104000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (41379184310890108291597) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (244004286828232371506691) (274877906944000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0872  hN3W0873 hN3W0874 hN3W0875
      have hN3W0877 : (8589934592000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0878 : (164926744166400000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0879 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0880 : ((5469968113917530611393 : Int) * (164926744166400000000000) + (41379184311281355497083) * (8589934592000000000000)) * (824633720832000000000000) = (732012860492489716179143) * (8589934592000000000000) * (164926744166400000000000) := by decide +kernel
      have hN3W0881 : (Li2Lean.P0.Q11Data.N3.frac (5469968113917530611393) (8589934592000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (41379184311281355497083) (164926744166400000000000)) = (Li2Lean.P0.Q11Data.N3.frac (732012860492489716179143) (824633720832000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0877  hN3W0878 hN3W0879 hN3W0880
      have hN3W0882 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (244004286828232371506691) (274877906944000000000000)), (Li2Lean.P0.Q11Data.N3.frac (732012860492489716179143) (824633720832000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0871, hN3W0643]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0876, hN3W0881]
      have hN3W0883 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0884 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0885 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0886 : ((244004286828232371506691 : Int) * (549755813888000000000000) + (3471712356855242948481) * (274877906944000000000000)) * (549755813888000000000000) = (491480286013319985961863) * (274877906944000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0887 : (Li2Lean.P0.Q11Data.N3.frac (244004286828232371506691) (274877906944000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (3471712356855242948481) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (491480286013319985961863) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0883  hN3W0884 hN3W0885 hN3W0886
      have hN3W0888 : (824633720832000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0889 : (274877906944000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0890 : (50331648000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0891 : ((732012860492489716179143 : Int) * (274877906944000000000000) + (1735856178544653350163) * (824633720832000000000000)) * (50331648000000000000) = (44996364076423564223) * (824633720832000000000000) * (274877906944000000000000) := by decide +kernel
      have hN3W0892 : (Li2Lean.P0.Q11Data.N3.frac (732012860492489716179143) (824633720832000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (1735856178544653350163) (274877906944000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (44996364076423564223) (50331648000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0888  hN3W0889 hN3W0890 hN3W0891
      have hN3W0893 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F03.g q11EdgeS005G010082F02.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (491480286013319985961863) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (44996364076423564223) (50331648000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0882, hN3W0687]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0887, hN3W0892]
      have hN3W0894 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0895 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0896 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0897 : ((491480286013319985961863 : Int) * (1) + (0) * (549755813888000000000000)) * (549755813888000000000000) = (491480286013319985961863) * (549755813888000000000000) * (1) := by decide +kernel
      have hN3W0898 : (Li2Lean.P0.Q11Data.N3.frac (491480286013319985961863) (549755813888000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (491480286013319985961863) (549755813888000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0894  hN3W0895 hN3W0896 hN3W0897
      have hN3W0899 : (50331648000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0900 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0901 : (50331648000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0902 : ((44996364076423564223 : Int) * (1) + (0) * (50331648000000000000)) * (50331648000000000000) = (44996364076423564223) * (50331648000000000000) * (1) := by decide +kernel
      have hN3W0903 : (Li2Lean.P0.Q11Data.N3.frac (44996364076423564223) (50331648000000000000)) + (Li2Lean.P0.Q11Data.N3.frac (0) (1)) = (Li2Lean.P0.Q11Data.N3.frac (44996364076423564223) (50331648000000000000)) := Li2Lean.P0.Q11Data.N3.add hN3W0899  hN3W0900 hN3W0901 hN3W0902
      have hN3W0904 : (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F03.g q11EdgeS005G010082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F04.g q11EdgeS005G010082F03.g))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (491480286013319985961863) (549755813888000000000000)), (Li2Lean.P0.Q11Data.N3.frac (44996364076423564223) (50331648000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0893, hN3W0731]; unfold Li2Lean.P0.CA.Contour.QI.add; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0898, hN3W0903]
      have hN3W0905 : (286760826235594301799137280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0906 : (50331648000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0907 : (286760826235594301799137280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0908 : ((-844495720048454093428092010386634612135102383580267 : Int) * (50331648000000000000) - (44996364076423564223) * (286760826235594301799137280000000000000000000000000)) * (286760826235594301799137280000000000000000000000000) = (-1100859162392977272572480852750173599852602383580267) * (286760826235594301799137280000000000000000000000000) * (50331648000000000000) := by decide +kernel
      have hN3W0909 : (Li2Lean.P0.Q11Data.N3.frac (-844495720048454093428092010386634612135102383580267) (286760826235594301799137280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (44996364076423564223) (50331648000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-1100859162392977272572480852750173599852602383580267) (286760826235594301799137280000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0905  hN3W0906 hN3W0907 hN3W0908
      have hN3W0910 : (286760826235594301799137280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0911 : (549755813888000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0912 : (4588173219769508828786196480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0913 : ((-844495719231064990546696889075685679452473670359723 : Int) * (549755813888000000000000) - (491480286013319985961863) * (286760826235594301799137280000000000000000000000000)) * (4588173219769508828786196480000000000000000000000000) = (-17613746585164100060329744313581635367387944204271193) * (286760826235594301799137280000000000000000000000000) * (549755813888000000000000) := by decide +kernel
      have hN3W0914 : (Li2Lean.P0.Q11Data.N3.frac (-844495719231064990546696889075685679452473670359723) (286760826235594301799137280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (491480286013319985961863) (549755813888000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-17613746585164100060329744313581635367387944204271193) (4588173219769508828786196480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0910  hN3W0911 hN3W0912 hN3W0913
      have hN3W0915 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082E0.g q11EdgeS005G010082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F03.g q11EdgeS005G010082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F04.g q11EdgeS005G010082F03.g)))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-1100859162392977272572480852750173599852602383580267) (286760826235594301799137280000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-17613746585164100060329744313581635367387944204271193) (4588173219769508828786196480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0858, hN3W0904]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0909, hN3W0914]
      have hN3W0916 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0917 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0918 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0919 : ((4462013570425458314171 : Int) * (1099511627776) - (-179514438411) * (51539607552000000000000)) * (51539607552000000000000) = (12876752870941083314171) * (51539607552000000000000) * (1099511627776) := by decide +kernel
      have hN3W0920 : (Li2Lean.P0.Q11Data.N3.frac (4462013570425458314171) (51539607552000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-179514438411) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (12876752870941083314171) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0916  hN3W0917 hN3W0918 hN3W0919
      have hN3W0921 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0922 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hN3W0923 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0924 : ((8924027140935469454039 : Int) * (1099511627776) - (-179514438495) * (103079215104000000000000)) * (103079215104000000000000) = (25753505749841719454039) * (103079215104000000000000) * (1099511627776) := by decide +kernel
      have hN3W0925 : (Li2Lean.P0.Q11Data.N3.frac (8924027140935469454039) (103079215104000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (-179514438495) (1099511627776)) = (Li2Lean.P0.Q11Data.N3.frac (25753505749841719454039) (103079215104000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0921  hN3W0922 hN3W0923 hN3W0924
      have hN3W0926 : (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G010082FS48.v) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12876752870941083314171) (51539607552000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25753505749841719454039) (103079215104000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0021, hN3W0018]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0920, hN3W0925]
      have hN3W0927 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0928 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0929 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0930 : ((2 : Int) * (12876752870941083314171)) * (25769803776000000000000) = (12876752870941083314171) * (1) * (51539607552000000000000) := by decide +kernel
      have hN3W0931 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (12876752870941083314171) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (12876752870941083314171) (25769803776000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0927  hN3W0928 hN3W0929 hN3W0930
      have hN3W0932 : (1 : Int) ≠ 0 := by decide +kernel
      have hN3W0933 : (103079215104000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0934 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0935 : ((2 : Int) * (25753505749841719454039)) * (51539607552000000000000) = (25753505749841719454039) * (1) * (103079215104000000000000) := by decide +kernel
      have hN3W0936 : (Li2Lean.P0.Q11Data.N3.frac (2) (1)) * (Li2Lean.P0.Q11Data.N3.frac (25753505749841719454039) (103079215104000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (25753505749841719454039) (51539607552000000000000)) := Li2Lean.P0.Q11Data.N3.mul hN3W0932  hN3W0933 hN3W0934 hN3W0935
      have hN3W0937 : (0 : Int) < 1 := by decide +kernel
      have hN3W0938 : (0 : Int) < (1) := by decide +kernel
      have hN3W0939 : (0 : Int) * (1) ≤ (2) * 1 := by decide +kernel
      have hN3W0940 : (0 : Rat) ≤ (Li2Lean.P0.Q11Data.N3.frac (2) (1)) := by rw [show (0 : Rat) = (Li2Lean.P0.Q11Data.N3.frac (0) (1)) from Li2Lean.P0.Q11Data.N3.ofInt 0] <;> exact Li2Lean.P0.Q11Data.N3.le hN3W0937 hN3W0938 hN3W0939
      have hN3W0941 : (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G010082FS48.v)) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (12876752870941083314171) (25769803776000000000000)), (Li2Lean.P0.Q11Data.N3.frac (25753505749841719454039) (51539607552000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0022, hN3W0926]; unfold Li2Lean.P0.CA.Contour.QI.smul; rw [if_pos hN3W0940]; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0931, hN3W0936]
      have hN3W0942 : (286760826235594301799137280000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0943 : (51539607552000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0944 : (95586942078531433933045760000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0945 : ((-1100859162392977272572480852750173599852602383580267 : Int) * (51539607552000000000000) - (25753505749841719454039) * (286760826235594301799137280000000000000000000000000)) * (95586942078531433933045760000000000000000000000000) = (-414716298349442438242876259304774117856784616141339) * (286760826235594301799137280000000000000000000000000) * (51539607552000000000000) := by decide +kernel
      have hN3W0946 : (Li2Lean.P0.Q11Data.N3.frac (-1100859162392977272572480852750173599852602383580267) (286760826235594301799137280000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (25753505749841719454039) (51539607552000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-414716298349442438242876259304774117856784616141339) (95586942078531433933045760000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0942  hN3W0943 hN3W0944 hN3W0945
      have hN3W0947 : (4588173219769508828786196480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0948 : (25769803776000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0949 : (4588173219769508828786196480000000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hN3W0950 : ((-17613746585164100060329744313581635367387944204271193 : Int) * (25769803776000000000000) - (12876752870941083314171) * (4588173219769508828786196480000000000000000000000000)) * (4588173219769508828786196480000000000000000000000000) = (-19906382306941123218413038189476410670723803579271193) * (4588173219769508828786196480000000000000000000000000) * (25769803776000000000000) := by decide +kernel
      have hN3W0951 : (Li2Lean.P0.Q11Data.N3.frac (-17613746585164100060329744313581635367387944204271193) (4588173219769508828786196480000000000000000000000000)) - (Li2Lean.P0.Q11Data.N3.frac (12876752870941083314171) (25769803776000000000000)) = (Li2Lean.P0.Q11Data.N3.frac (-19906382306941123218413038189476410670723803579271193) (4588173219769508828786196480000000000000000000000000)) := Li2Lean.P0.Q11Data.N3.sub hN3W0947  hN3W0948 hN3W0949 hN3W0950
      have hN3W0952 : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082E0.g q11EdgeS005G010082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F03.g q11EdgeS005G010082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F04.g q11EdgeS005G010082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G010082FS48.v))) = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-414716298349442438242876259304774117856784616141339) (95586942078531433933045760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-19906382306941123218413038189476410670723803579271193) (4588173219769508828786196480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by rw [hN3W0915, hN3W0941]; unfold Li2Lean.P0.CA.Contour.QI.sub; change (⟨_, _⟩ : Li2Lean.P0.CA.Contour.QI) = _; rw [hN3W0946, hN3W0951]
      have hN3W0953 : q11EdgeS005G010082W = ((⟨(Li2Lean.P0.Q11Data.N3.frac (-414716298349442438242876259304774117856784616141339) (95586942078531433933045760000000000000000000000000)), (Li2Lean.P0.Q11Data.N3.frac (-19906382306941123218413038189476410670723803579271193) (4588173219769508828786196480000000000000000000000000))⟩) : Li2Lean.P0.CA.Contour.QI) := by unfold q11EdgeS005G010082W Li2Lean.P0.Q11Data.N3.frac <;> push_cast <;> rfl
      change q11QIFields082 (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082E0.g q11EdgeS005G010082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F03.g q11EdgeS005G010082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F04.g q11EdgeS005G010082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G010082FS48.v))) q11EdgeS005G010082W
      have hN3FieldEquality : (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.sub (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P08.g) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082E0.g q11EdgeS005G010082E2.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.smul q11EdgeS005G010082X q11EdgeGlobals082L11) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F00.g q11EdgeS005G010082E0.g)) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt ((1 : Rat) / (2 : Rat))) (Li2Lean.P0.CA.Contour.QI.smul ((1 : Rat) / (2 : Rat)) q11EdgeGlobals082L2)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P00.g q11EdgeS005G010082P01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P01.g q11EdgeS005G010082P02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P02.g q11EdgeS005G010082P03.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P03.g q11EdgeS005G010082P04.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 4) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P04.g q11EdgeS005G010082P05.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 5) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P05.g q11EdgeS005G010082P06.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 6) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P06.g q11EdgeS005G010082P07.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoPQ 7) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082P07.g q11EdgeS005G010082P08.g))))) (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.add (Li2Lean.P0.CA.Contour.QI.pt (0 : Rat)) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 0) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F01.g q11EdgeS005G010082F00.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 1) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F02.g q11EdgeS005G010082F01.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 2) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F03.g q11EdgeS005G010082F02.g))) (Li2Lean.P0.CA.Contour.QI.smul (Li2Lean.P0.Q11Data.q11RhoFQ 3) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeS005G010082F04.g q11EdgeS005G010082F03.g)))) (Li2Lean.P0.CA.Contour.QI.smul (2 : Rat) (Li2Lean.P0.CA.Contour.QI.sub q11EdgeGlobals082MLC q11LiteralS005G010082FS48.v))) = q11EdgeS005G010082W := hN3W0952.trans hN3W0953.symm
      rw [hN3FieldEquality]
      exact ⟨rfl, rfl⟩)
theorem q11EdgeS005G010082DCore_exact : q11DIcore q11EdgeS005G010082Xp q11EdgeS005G010082Yp q11EdgeS005G010082PE q11EdgeS005G010082FE q11EdgeS005G010082E0 q11EdgeS005G010082E2 q11LiteralS005G010082FS48 = q11EdgeS005G010082D := by
  refine q11DICore082_exact q11EdgeS005G010082Xp q11EdgeS005G010082Yp q11EdgeS005G010082PE q11EdgeS005G010082FE q11EdgeS005G010082E0 q11EdgeS005G010082E2 q11LiteralS005G010082FS48 q11EdgeGlobals082L11 q11EdgeS005G010082D
    q11EdgeGlobals082L11_eq ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hBridge5 : q11EdgeS005G010082Xp = N3.frac (-2891299045384200000) (2278970291102681969) := by simp only [q11EdgeS005G010082Xp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge6 : q11EdgeS005G010082Yp = N3.frac (-63884196662514170901) (455794058220536393800) := by simp only [q11EdgeS005G010082Yp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge7 : q11EdgeGlobals082L11.lo = N3.frac (1257187716482548928405104471) (524288000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge8 : q11EdgeGlobals082L11.hi = N3.frac (157148464642155793327314923) (65536000000000000000000000) := by simp only [q11EdgeGlobals082L11, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge9 : q11LiteralS005G010082FS48.c0 = N3.frac (137110653298893177749771105699140021641045131204782221820933468564762755917591999061822525831323639551155740928056095271616432284254599057584415270414337213492425806980371277571187946377545678771249608470741013306352962650786890278300262760837702304756193992819721315116629880029717743756306103098805607118544164713327169906261420289510972012137360535751985216097792342696348128063940048621253823625348109225725015813150044997026094763760954277420698405997932620684684945896627830464167314793840159836664086397191380377047452582438827887147469498292688417683421513609350352023945313645601292087315259715424992661961576352309858327373562174004858935178421634319555231733395718684120466862193115082863406531354795240497242516474106175051182226552718903575346221946173318325143803308229026443252275446661302616852911943039710453068360186189036748414897753103470125459606341242804112641) (148407502999420264211121068339605536845416929423276761154027536106029558722239088536537581896063284467795956327972616914951550789576901794411784170234566966363544735616166261306150455778346634236170797233397741137375443568659273771124673216910593604938871604106583856282969387858784110933433851722594760610082899448465954113865890760562354717618443616437646670329799792681847567216046123709738103568096111733726263847961905662382285124687010522428145391170486315018865887448427610244503518691984299178045567460374983988244917892804027166154896622869596885809601431656044731437984024328120899217297428705047667227009064930310501073708887421332751548282013750781853460971972481078146117475019172819621126374589502122825497291727649488979225720243247532025730243868536022376106925036733460545730621811138813194538850439662768777307295258882638780393822419054703252371606341242804112641) := by simp only [q11LiteralS005G010082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge10 : q11LiteralS005G010082FS48.c1 = N3.frac (90206606404263324790770295517368858115578832178322559772907588552713328778326063606367299373737879143186432829154296139229521347960725369998280555421155854771923836404379499575851623956991758438351947139401679861061156239514386382980285357384224092747733229418248369481606293091110261152985468024482147161353267443666711515204814075304496633260118450675776822361651887198046139122916154134926897986660265065619138244177362601661358917458377421223030542718475172573559721940184947939741059349397315284097770382997756597648261597846722371543671443260197014440437260961876875878879103522247915740273155936052904070871887196993426246294717903489381803643767007248771928062826092445087745972845724149041138802055275113245875492309255916236557865293715878903719018454655317615324789413256430806840614438907188092544962870345016447866475383862744569816923836137883328652804455641569853028846418101724329871) (338216290312410946982869345137839860124305298870680961479847722048809449983408511635488450845804682509575262119143452096692896036733282423966306897438499812995231285887258032105912124237245301133644784464591273518812218226059513663906984839351778419224223105136349666916953440419373410112208673146052048688766034698721148319067094399448400719689577405201496796887983225335647542764358593179807309799705627022476692369995540383236149194258589921540405277872752657733723211522007739881487698117865590391942820043117708667364493943691161620300378548246317414133901783766390907621900904152537166180981349331176894187279426473593678120199285647505983097040740960850717798686009270888721439253483915723351525861515991748541422949849675153963749793887669115895730088899371044761730366323086357886647923053561402938514923068422167312426809666604323231448428662842017297400846192303779049053153581898275670129) := by simp only [q11LiteralS005G010082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge11 : q11LiteralS005G010082FS48.s0 = N3.frac (-56793095517621224939797551446318913266176273759415524879835860355623823402163188580564982735786978903611729831603999496747085403026242869192493820722728794136819936509103863290511667341335229137233101503434082136409555575590870266559949989585037147856421375175345852032246182968430576514865697116361122668089564601321183604903766607101252813041256410044199926372610144519743457828347627741599161334593981952276559391856743409641644408913210894896863402066985447539993329300029440705933322296546406252870732227173874345141436778266910057689857581141212106533475952889654250404928708710497097834182045530364653193540143501942949000870083323923277535531780521905059372376622554048623487324171838520316357213245833995766201107931795365801464592514079197256537636894308799384029535165466934114691021632641239093803912478621180130119475026084617238159779169548739256671225888928000000000) (148407502999420264211121068339605536845416929423276761154027536106029558722239088536537581896063284467795956327972616914951550789576901794411784170234566966363544735616166261306150455778346634236170797233397741137375443568659273771124673216910593604938871604106583856282969387858784110933433851722594760610082899448465954113865890760562354717618443616437646670329799792681847567216046123709738103568096111733726263847961905662382285124687010522428145391170486315018865887448427610244503518691984299178045567460374983988244917892804027166154896622869596885809601431656044731437984024328120899217297428705047667227009064930310501073708887421332751548282013750781853460971972481078146117475019172819621126374589502122825497291727649488979225720243247532025730243868536022376106925036733460545730621811138813194538850439662768777307295258882638780393822419054703252371606341242804112641) := by simp only [q11LiteralS005G010082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge12 : q11LiteralS005G010082FS48.s1 = N3.frac (325964763730246404531577210170062482923310623272993862008360097545896928240272311167459239786196437063184371771813415484251623299358621430284461224731458076439475348732982513149563444052646507583985027302460994392122151670977511551477201419840488898825105998321304280931104823186067656496088320123377834910110153394730948356951511387957235588740484774238799707293712024763379476265571663411554130769128831724983806431264173433986712559074463690248433494740052698443935680795126148427100494463360338223230100760930542140393387515046393037282306965375460319136302893112820818347414677527910056790506129816287084723565934806984538497841629670448884032686356934530182138409677722994665203372216332685323231906590060026202563491024511760100404307273534223808429876123320495316437399976720587972621694481383365306966468237877561363497112629513246974881505265021872788887398758215900191674546137966000000000) (338216290312410946982869345137839860124305298870680961479847722048809449983408511635488450845804682509575262119143452096692896036733282423966306897438499812995231285887258032105912124237245301133644784464591273518812218226059513663906984839351778419224223105136349666916953440419373410112208673146052048688766034698721148319067094399448400719689577405201496796887983225335647542764358593179807309799705627022476692369995540383236149194258589921540405277872752657733723211522007739881487698117865590391942820043117708667364493943691161620300378548246317414133901783766390907621900904152537166180981349331176894187279426473593678120199285647505983097040740960850717798686009270888721439253483915723351525861515991748541422949849675153963749793887669115895730088899371044761730366323086357886647923053561402938514923068422167312426809666604323231448428662842017297400846192303779049053153581898275670129) := by simp only [q11LiteralS005G010082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge13 : q11LiteralS005G010082FS48.v.lo = N3.frac (-179514438495) (1099511627776) := by simp only [q11LiteralS005G010082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge14 : q11LiteralS005G010082FS48.v.hi = N3.frac (-179514438411) (1099511627776) := by simp only [q11LiteralS005G010082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge15 : q11LiteralS005G010082FS48.d.lo = N3.frac (261596758297) (1099511627776) := by simp only [q11LiteralS005G010082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge16 : q11LiteralS005G010082FS48.d.hi = N3.frac (65399189787) (274877906944) := by simp only [q11LiteralS005G010082FS48, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge17 : q11EdgeS005G010082P00.g.lo = N3.frac (18665710127) (137438953472) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge18 : q11EdgeS005G010082P00.g.hi = N3.frac (37331420255) (274877906944) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge19 : q11EdgeS005G010082P00.l.lo = N3.frac (653656261141) (2199023255552) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge20 : q11EdgeS005G010082P00.l.hi = N3.frac (653656261143) (2199023255552) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge21 : q11EdgeS005G010082P00.a.lo = N3.frac (311034067357) (549755813888) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge22 : q11EdgeS005G010082P00.a.hi = N3.frac (155517033679) (274877906944) := by simp only [q11EdgeS005G010082P00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge23 : (q11EdgeS005G010082PE.getD 0 dflt).g.lo = q11EdgeS005G010082P00.g.lo := by rfl
  have hBridge24 : (q11EdgeS005G010082PE.getD 0 dflt).g.lo = N3.frac (18665710127) (137438953472) := hBridge23.trans hBridge17
  have hBridge25 : (q11EdgeS005G010082PE.getD 0 dflt).g.hi = q11EdgeS005G010082P00.g.hi := by rfl
  have hBridge26 : (q11EdgeS005G010082PE.getD 0 dflt).g.hi = N3.frac (37331420255) (274877906944) := hBridge25.trans hBridge18
  have hBridge27 : (q11EdgeS005G010082PE.getD 0 dflt).l.lo = q11EdgeS005G010082P00.l.lo := by rfl
  have hBridge28 : (q11EdgeS005G010082PE.getD 0 dflt).l.lo = N3.frac (653656261141) (2199023255552) := hBridge27.trans hBridge19
  have hBridge29 : (q11EdgeS005G010082PE.getD 0 dflt).l.hi = q11EdgeS005G010082P00.l.hi := by rfl
  have hBridge30 : (q11EdgeS005G010082PE.getD 0 dflt).l.hi = N3.frac (653656261143) (2199023255552) := hBridge29.trans hBridge20
  have hBridge31 : (q11EdgeS005G010082PE.getD 0 dflt).a.lo = q11EdgeS005G010082P00.a.lo := by rfl
  have hBridge32 : (q11EdgeS005G010082PE.getD 0 dflt).a.lo = N3.frac (311034067357) (549755813888) := hBridge31.trans hBridge21
  have hBridge33 : (q11EdgeS005G010082PE.getD 0 dflt).a.hi = q11EdgeS005G010082P00.a.hi := by rfl
  have hBridge34 : (q11EdgeS005G010082PE.getD 0 dflt).a.hi = N3.frac (155517033679) (274877906944) := hBridge33.trans hBridge22
  have hInt35 : 0 < (2278970291102681969 : Int) := by decide +kernel
  have hInt36 : 0 < (1 : Int) := by decide +kernel
  have hInt37 : (-2891299045384200000 : Int) * 1 < (0 : Int) * 2278970291102681969 := by decide +kernel
  have hBridge38 : q11EdgeS005G010082Xp < (0 : Rat) := by simpa only [hBridge5, hBridge1] using N3.lt hInt35 hInt36 hInt37
  have hInt39 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (-2891299045384200000 : Int) * (653656261143 : Int) * (78304822950732950677951086592 : Int) = (-29529933185190019436970946875 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge43 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) = N3.frac (-29529933185190019436970946875) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge30).trans (N3.mul hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6023447919287150052150083584 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (-2891299045384200000 : Int) * (653656261141 : Int) * (6023447919287150052150083584 : Int) = (-2271533321930743564754053125 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge48 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) = N3.frac (-2271533321930743564754053125) (6023447919287150052150083584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge28).trans (N3.mul hInt44 hInt45 hInt46 hInt47)
  have hInt49 : 0 < (455794058220536393800 : Int) := by decide +kernel
  have hInt50 : 0 < (1 : Int) := by decide +kernel
  have hInt51 : (-63884196662514170901 : Int) * 1 < (0 : Int) * 455794058220536393800 := by decide +kernel
  have hBridge52 : q11EdgeS005G010082Yp < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt49 hInt50 hInt51
  have hInt53 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt56 : (-63884196662514170901 : Int) * (155517033679 : Int) * (125287716721172721084721738547200 : Int) = (-9935080763920075712825578774779 : Int) * 455794058220536393800 * 274877906944 := by decide +kernel
  have hBridge57 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi) = N3.frac (-9935080763920075712825578774779) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge34).trans (N3.mul hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (19275033341718880166880267468800 : Int) ≠ 0 := by decide +kernel
  have hInt61 : (-63884196662514170901 : Int) * (311034067357 : Int) * (19275033341718880166880267468800 : Int) = (-1528473963675097479152972567589 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge62 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo) = N3.frac (-1528473963675097479152972567589) (19275033341718880166880267468800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge32).trans (N3.mul hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt66 : ((-29529933185190019436970946875 : Int) * 125287716721172721084721738547200 + (-9935080763920075712825578774779 : Int) * 78304822950732950677951086592) * (125287716721172721084721738547200 : Int) = (-57182973860224106811979093774779 : Int) * 78304822950732950677951086592 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge67 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) = N3.frac (-57182973860224106811979093774779) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge43 hBridge57).trans (N3.add hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (6023447919287150052150083584 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (19275033341718880166880267468800 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (19275033341718880166880267468800 : Int) ≠ 0 := by decide +kernel
  have hInt71 : ((-2271533321930743564754053125 : Int) * 19275033341718880166880267468800 + (-1528473963675097479152972567589 : Int) * 6023447919287150052150083584) * (19275033341718880166880267468800 : Int) = (-8797380593853476886365942567589 : Int) * 6023447919287150052150083584 * 19275033341718880166880267468800 := by decide +kernel
  have hBridge72 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) = N3.frac (-8797380593853476886365942567589) (19275033341718880166880267468800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge48 hBridge62).trans (N3.add hInt68 hInt69 hInt70 hInt71)
  have hBridge73 : q11EdgeS005G010082P01.g.lo = N3.frac (55899721681) (549755813888) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge74 : q11EdgeS005G010082P01.g.hi = N3.frac (55899721683) (549755813888) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge75 : q11EdgeS005G010082P01.l.lo = N3.frac (137208308817) (549755813888) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge76 : q11EdgeS005G010082P01.l.hi = N3.frac (274416617635) (1099511627776) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge77 : q11EdgeS005G010082P01.a.lo = N3.frac (132892346119) (274877906944) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge78 : q11EdgeS005G010082P01.a.hi = N3.frac (265784692239) (549755813888) := by simp only [q11EdgeS005G010082P01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge79 : (q11EdgeS005G010082PE.getD 1 dflt).g.lo = q11EdgeS005G010082P01.g.lo := by rfl
  have hBridge80 : (q11EdgeS005G010082PE.getD 1 dflt).g.lo = N3.frac (55899721681) (549755813888) := hBridge79.trans hBridge73
  have hBridge81 : (q11EdgeS005G010082PE.getD 1 dflt).g.hi = q11EdgeS005G010082P01.g.hi := by rfl
  have hBridge82 : (q11EdgeS005G010082PE.getD 1 dflt).g.hi = N3.frac (55899721683) (549755813888) := hBridge81.trans hBridge74
  have hBridge83 : (q11EdgeS005G010082PE.getD 1 dflt).l.lo = q11EdgeS005G010082P01.l.lo := by rfl
  have hBridge84 : (q11EdgeS005G010082PE.getD 1 dflt).l.lo = N3.frac (137208308817) (549755813888) := hBridge83.trans hBridge75
  have hBridge85 : (q11EdgeS005G010082PE.getD 1 dflt).l.hi = q11EdgeS005G010082P01.l.hi := by rfl
  have hBridge86 : (q11EdgeS005G010082PE.getD 1 dflt).l.hi = N3.frac (274416617635) (1099511627776) := hBridge85.trans hBridge76
  have hBridge87 : (q11EdgeS005G010082PE.getD 1 dflt).a.lo = q11EdgeS005G010082P01.a.lo := by rfl
  have hBridge88 : (q11EdgeS005G010082PE.getD 1 dflt).a.lo = N3.frac (132892346119) (274877906944) := hBridge87.trans hBridge77
  have hBridge89 : (q11EdgeS005G010082PE.getD 1 dflt).a.hi = q11EdgeS005G010082P01.a.hi := by rfl
  have hBridge90 : (q11EdgeS005G010082PE.getD 1 dflt).a.hi = N3.frac (265784692239) (549755813888) := hBridge89.trans hBridge78
  have hInt91 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-2891299045384200000 : Int) * (274416617635 : Int) * (39152411475366475338975543296 : Int) = (-12397195384463070672974484375 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge95 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) = N3.frac (-12397195384463070672974484375) (39152411475366475338975543296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge86).trans (N3.mul hInt91 hInt92 hInt93 hInt94)
  have hInt96 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-2891299045384200000 : Int) * (137208308817 : Int) * (19576205737683237669487771648 : Int) = (-6198597692208947062695178125 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge100 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) = N3.frac (-6198597692208947062695178125) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge84).trans (N3.mul hInt96 hInt97 hInt98 hInt99)
  have hInt101 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-63884196662514170901 : Int) * (265784692239 : Int) * (250575433442345442169443477094400 : Int) = (-16979441548882079860898534337339 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge105 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi) = N3.frac (-16979441548882079860898534337339) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge90).trans (N3.mul hInt101 hInt102 hInt103 hInt104)
  have hInt106 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (9637516670859440083440133734400 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-63884196662514170901 : Int) * (132892346119 : Int) * (9637516670859440083440133734400 : Int) = (-653055444185315217855231544863 : Int) * 455794058220536393800 * 274877906944 := by decide +kernel
  have hBridge110 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo) = N3.frac (-653055444185315217855231544863) (9637516670859440083440133734400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge88).trans (N3.mul hInt106 hInt107 hInt108 hInt109)
  have hInt111 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt112 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (6772309011955282220795769651200 : Int) ≠ 0 := by decide +kernel
  have hInt114 : ((-12397195384463070672974484375 : Int) * 250575433442345442169443477094400 + (-16979441548882079860898534337339 : Int) * 39152411475366475338975543296) * (6772309011955282220795769651200 : Int) = (-2603283567822857626160411738847 : Int) * 39152411475366475338975543296 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge115 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) = N3.frac (-2603283567822857626160411738847) (6772309011955282220795769651200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge95 hBridge105).trans (N3.add hInt111 hInt112 hInt113 hInt114)
  have hInt116 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt117 : (9637516670859440083440133734400 : Int) ≠ 0 := by decide +kernel
  have hInt118 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt119 : ((-6198597692208947062695178125 : Int) * 9637516670859440083440133734400 + (-653055444185315217855231544863 : Int) * 19576205737683237669487771648) * (125287716721172721084721738547200 : Int) = (-48160746004546359033367150083219 : Int) * 19576205737683237669487771648 * 9637516670859440083440133734400 := by decide +kernel
  have hBridge120 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) = N3.frac (-48160746004546359033367150083219) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge100 hBridge110).trans (N3.add hInt116 hInt117 hInt118 hInt119)
  have hBridge121 : q11EdgeS005G010082P02.g.lo = N3.frac (80474346737) (1099511627776) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge122 : q11EdgeS005G010082P02.g.hi = N3.frac (20118586687) (274877906944) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge123 : q11EdgeS005G010082P02.l.lo = N3.frac (56986068643) (274877906944) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge124 : q11EdgeS005G010082P02.l.hi = N3.frac (455888549177) (2199023255552) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge125 : q11EdgeS005G010082P02.a.lo = N3.frac (54066547039) (137438953472) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge126 : q11EdgeS005G010082P02.a.hi = N3.frac (216266188157) (549755813888) := by simp only [q11EdgeS005G010082P02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge127 : (q11EdgeS005G010082PE.getD 2 dflt).g.lo = q11EdgeS005G010082P02.g.lo := by rfl
  have hBridge128 : (q11EdgeS005G010082PE.getD 2 dflt).g.lo = N3.frac (80474346737) (1099511627776) := hBridge127.trans hBridge121
  have hBridge129 : (q11EdgeS005G010082PE.getD 2 dflt).g.hi = q11EdgeS005G010082P02.g.hi := by rfl
  have hBridge130 : (q11EdgeS005G010082PE.getD 2 dflt).g.hi = N3.frac (20118586687) (274877906944) := hBridge129.trans hBridge122
  have hBridge131 : (q11EdgeS005G010082PE.getD 2 dflt).l.lo = q11EdgeS005G010082P02.l.lo := by rfl
  have hBridge132 : (q11EdgeS005G010082PE.getD 2 dflt).l.lo = N3.frac (56986068643) (274877906944) := hBridge131.trans hBridge123
  have hBridge133 : (q11EdgeS005G010082PE.getD 2 dflt).l.hi = q11EdgeS005G010082P02.l.hi := by rfl
  have hBridge134 : (q11EdgeS005G010082PE.getD 2 dflt).l.hi = N3.frac (455888549177) (2199023255552) := hBridge133.trans hBridge124
  have hBridge135 : (q11EdgeS005G010082PE.getD 2 dflt).a.lo = q11EdgeS005G010082P02.a.lo := by rfl
  have hBridge136 : (q11EdgeS005G010082PE.getD 2 dflt).a.lo = N3.frac (54066547039) (137438953472) := hBridge135.trans hBridge125
  have hBridge137 : (q11EdgeS005G010082PE.getD 2 dflt).a.hi = q11EdgeS005G010082P02.a.hi := by rfl
  have hBridge138 : (q11EdgeS005G010082PE.getD 2 dflt).a.hi = N3.frac (216266188157) (549755813888) := hBridge137.trans hBridge126
  have hInt139 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt140 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt141 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt142 : (-2891299045384200000 : Int) * (455888549177 : Int) * (78304822950732950677951086592 : Int) = (-20595470734953875258731303125 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge143 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) = N3.frac (-20595470734953875258731303125) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge134).trans (N3.mul hInt139 hInt140 hInt141 hInt142)
  have hInt144 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt145 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt146 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt147 : (-2891299045384200000 : Int) * (56986068643 : Int) * (9788102868841618834743885824 : Int) = (-2574433841682881148556884375 : Int) * 2278970291102681969 * 274877906944 := by decide +kernel
  have hBridge148 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) = N3.frac (-2574433841682881148556884375) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge132).trans (N3.mul hInt144 hInt145 hInt146 hInt147)
  have hInt149 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt150 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt151 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt152 : (-63884196662514170901 : Int) * (216266188157 : Int) * (250575433442345442169443477094400 : Int) = (-13815991695674081112754520219457 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge153 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi) = N3.frac (-13815991695674081112754520219457) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge138).trans (N3.mul hInt149 hInt150 hInt151 hInt152)
  have hInt154 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt155 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt156 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt157 : (-63884196662514170901 : Int) * (54066547039 : Int) * (62643858360586360542360869273600 : Int) = (-3453997923902549229023001512139 : Int) * 455794058220536393800 * 137438953472 := by decide +kernel
  have hBridge158 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo) = N3.frac (-3453997923902549229023001512139) (62643858360586360542360869273600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge136).trans (N3.mul hInt154 hInt155 hInt156 hInt157)
  have hInt159 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt160 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt161 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt162 : ((-20595470734953875258731303125 : Int) * 250575433442345442169443477094400 + (-13815991695674081112754520219457 : Int) * 78304822950732950677951086592) * (250575433442345442169443477094400 : Int) = (-79721498047526481940694690219457 : Int) * 78304822950732950677951086592 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge163 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) = N3.frac (-79721498047526481940694690219457) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge143 hBridge153).trans (N3.add hInt159 hInt160 hInt161 hInt162)
  have hInt164 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt165 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt166 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt167 : ((-2574433841682881148556884375 : Int) * 62643858360586360542360869273600 + (-3453997923902549229023001512139 : Int) * 9788102868841618834743885824) * (62643858360586360542360869273600 : Int) = (-19930374510672988579787061512139 : Int) * 9788102868841618834743885824 * 62643858360586360542360869273600 := by decide +kernel
  have hBridge168 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) = N3.frac (-19930374510672988579787061512139) (62643858360586360542360869273600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge148 hBridge158).trans (N3.add hInt164 hInt165 hInt166 hInt167)
  have hBridge169 : q11EdgeS005G010082P03.g.lo = N3.frac (3404966797) (68719476736) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge170 : q11EdgeS005G010082P03.g.hi = N3.frac (27239734425) (549755813888) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge171 : q11EdgeS005G010082P03.l.lo = N3.frac (189485576415) (1099511627776) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge172 : q11EdgeS005G010082P03.l.hi = N3.frac (378971153375) (2199023255552) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge173 : q11EdgeS005G010082P03.a.lo = N3.frac (325517839595) (1099511627776) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge174 : q11EdgeS005G010082P03.a.hi = N3.frac (325517839597) (1099511627776) := by simp only [q11EdgeS005G010082P03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge175 : (q11EdgeS005G010082PE.getD 3 dflt).g.lo = q11EdgeS005G010082P03.g.lo := by rfl
  have hBridge176 : (q11EdgeS005G010082PE.getD 3 dflt).g.lo = N3.frac (3404966797) (68719476736) := hBridge175.trans hBridge169
  have hBridge177 : (q11EdgeS005G010082PE.getD 3 dflt).g.hi = q11EdgeS005G010082P03.g.hi := by rfl
  have hBridge178 : (q11EdgeS005G010082PE.getD 3 dflt).g.hi = N3.frac (27239734425) (549755813888) := hBridge177.trans hBridge170
  have hBridge179 : (q11EdgeS005G010082PE.getD 3 dflt).l.lo = q11EdgeS005G010082P03.l.lo := by rfl
  have hBridge180 : (q11EdgeS005G010082PE.getD 3 dflt).l.lo = N3.frac (189485576415) (1099511627776) := hBridge179.trans hBridge171
  have hBridge181 : (q11EdgeS005G010082PE.getD 3 dflt).l.hi = q11EdgeS005G010082P03.l.hi := by rfl
  have hBridge182 : (q11EdgeS005G010082PE.getD 3 dflt).l.hi = N3.frac (378971153375) (2199023255552) := hBridge181.trans hBridge172
  have hBridge183 : (q11EdgeS005G010082PE.getD 3 dflt).a.lo = q11EdgeS005G010082P03.a.lo := by rfl
  have hBridge184 : (q11EdgeS005G010082PE.getD 3 dflt).a.lo = N3.frac (325517839595) (1099511627776) := hBridge183.trans hBridge173
  have hBridge185 : (q11EdgeS005G010082PE.getD 3 dflt).a.hi = q11EdgeS005G010082P03.a.hi := by rfl
  have hBridge186 : (q11EdgeS005G010082PE.getD 3 dflt).a.hi = N3.frac (325517839597) (1099511627776) := hBridge185.trans hBridge174
  have hInt187 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt188 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt189 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt190 : (-2891299045384200000 : Int) * (378971153375 : Int) * (78304822950732950677951086592 : Int) = (-17120608343457605375026171875 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge191 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) = N3.frac (-17120608343457605375026171875) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge182).trans (N3.mul hInt187 hInt188 hInt189 hInt190)
  have hInt192 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt193 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt194 : (1058173283118012846999339008 : Int) ≠ 0 := by decide +kernel
  have hInt195 : (-2891299045384200000 : Int) * (189485576415 : Int) * (1058173283118012846999339008 : Int) = (-231359571876167391103734375 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge196 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) = N3.frac (-231359571876167391103734375) (1058173283118012846999339008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge180).trans (N3.mul hInt192 hInt193 hInt194 hInt195)
  have hInt197 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt198 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt199 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt200 : (-63884196662514170901 : Int) * (325517839597 : Int) * (501150866884690884338886954188800 : Int) = (-20795445681971490626091162966897 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge201 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi) = N3.frac (-20795445681971490626091162966897) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge186).trans (N3.mul hInt197 hInt198 hInt199 hInt200)
  have hInt202 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt203 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt204 : (7710013336687552066752106987520 : Int) ≠ 0 := by decide +kernel
  have hInt205 : (-63884196662514170901 : Int) * (325517839595 : Int) * (7710013336687552066752106987520 : Int) = (-319929933566826495888709763463 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge206 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo) = N3.frac (-319929933566826495888709763463) (7710013336687552066752106987520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge184).trans (N3.mul hInt202 hInt203 hInt204 hInt205)
  have hInt207 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt208 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt209 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt210 : ((-17120608343457605375026171875 : Int) * 501150866884690884338886954188800 + (-20795445681971490626091162966897 : Int) * 78304822950732950677951086592) * (501150866884690884338886954188800 : Int) = (-130367339080100165026258662966897 : Int) * 78304822950732950677951086592 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge211 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) = N3.frac (-130367339080100165026258662966897) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge191 hBridge201).trans (N3.add hInt207 hInt208 hInt209 hInt210)
  have hInt212 : (1058173283118012846999339008 : Int) ≠ 0 := by decide +kernel
  have hInt213 : (7710013336687552066752106987520 : Int) ≠ 0 := by decide +kernel
  have hInt214 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt215 : ((-231359571876167391103734375 : Int) * 7710013336687552066752106987520 + (-319929933566826495888709763463 : Int) * 1058173283118012846999339008) * (100230173376938176867777390837760 : Int) = (-26073467784479319731898946925019 : Int) * 1058173283118012846999339008 * 7710013336687552066752106987520 := by decide +kernel
  have hBridge216 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) = N3.frac (-26073467784479319731898946925019) (100230173376938176867777390837760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge196 hBridge206).trans (N3.add hInt212 hInt213 hInt214 hInt215)
  have hBridge217 : q11EdgeS005G010082P04.g.lo = N3.frac (8170697853) (274877906944) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge218 : q11EdgeS005G010082P04.g.hi = N3.frac (32682791767) (1099511627776) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge219 : q11EdgeS005G010082P04.l.lo = N3.frac (161100527549) (1099511627776) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge220 : q11EdgeS005G010082P04.l.hi = N3.frac (322201058269) (2199023255552) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge221 : q11EdgeS005G010082P04.a.lo = N3.frac (105886157703) (549755813888) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge222 : q11EdgeS005G010082P04.a.hi = N3.frac (13235769713) (68719476736) := by simp only [q11EdgeS005G010082P04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge223 : (q11EdgeS005G010082PE.getD 4 dflt).g.lo = q11EdgeS005G010082P04.g.lo := by rfl
  have hBridge224 : (q11EdgeS005G010082PE.getD 4 dflt).g.lo = N3.frac (8170697853) (274877906944) := hBridge223.trans hBridge217
  have hBridge225 : (q11EdgeS005G010082PE.getD 4 dflt).g.hi = q11EdgeS005G010082P04.g.hi := by rfl
  have hBridge226 : (q11EdgeS005G010082PE.getD 4 dflt).g.hi = N3.frac (32682791767) (1099511627776) := hBridge225.trans hBridge218
  have hBridge227 : (q11EdgeS005G010082PE.getD 4 dflt).l.lo = q11EdgeS005G010082P04.l.lo := by rfl
  have hBridge228 : (q11EdgeS005G010082PE.getD 4 dflt).l.lo = N3.frac (161100527549) (1099511627776) := hBridge227.trans hBridge219
  have hBridge229 : (q11EdgeS005G010082PE.getD 4 dflt).l.hi = q11EdgeS005G010082P04.l.hi := by rfl
  have hBridge230 : (q11EdgeS005G010082PE.getD 4 dflt).l.hi = N3.frac (322201058269) (2199023255552) := hBridge229.trans hBridge220
  have hBridge231 : (q11EdgeS005G010082PE.getD 4 dflt).a.lo = q11EdgeS005G010082P04.a.lo := by rfl
  have hBridge232 : (q11EdgeS005G010082PE.getD 4 dflt).a.lo = N3.frac (105886157703) (549755813888) := hBridge231.trans hBridge221
  have hBridge233 : (q11EdgeS005G010082PE.getD 4 dflt).a.hi = q11EdgeS005G010082P04.a.hi := by rfl
  have hBridge234 : (q11EdgeS005G010082PE.getD 4 dflt).a.hi = N3.frac (13235769713) (68719476736) := hBridge233.trans hBridge222
  have hInt235 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt236 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt237 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt238 : (-2891299045384200000 : Int) * (322201058269 : Int) * (78304822950732950677951086592 : Int) = (-14555931440545917182686715625 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge239 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) = N3.frac (-14555931440545917182686715625) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge230).trans (N3.mul hInt235 hInt236 hInt237 hInt238)
  have hInt240 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt241 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt242 : (3011723959643575026075041792 : Int) ≠ 0 := by decide +kernel
  have hInt243 : (-2891299045384200000 : Int) * (161100527549 : Int) * (3011723959643575026075041792 : Int) = (-559843511434272492054478125 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge244 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) = N3.frac (-559843511434272492054478125) (3011723959643575026075041792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge228).trans (N3.mul hInt240 hInt241 hInt242 hInt243)
  have hInt245 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt246 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt247 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt248 : (-63884196662514170901 : Int) * (13235769713 : Int) * (31321929180293180271180434636800 : Int) = (-845556515325040745644761721413 : Int) * 455794058220536393800 * 68719476736 := by decide +kernel
  have hBridge249 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi) = N3.frac (-845556515325040745644761721413) (31321929180293180271180434636800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge234).trans (N3.mul hInt245 hInt246 hInt247 hInt248)
  have hInt250 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt251 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt252 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt253 : (-63884196662514170901 : Int) * (105886157703 : Int) * (250575433442345442169443477094400 : Int) = (-6764452122536441768495579600403 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge254 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo) = N3.frac (-6764452122536441768495579600403) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge232).trans (N3.mul hInt250 hInt251 hInt252 hInt253)
  have hInt255 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt256 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt257 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt258 : ((-14555931440545917182686715625 : Int) * 31321929180293180271180434636800 + (-845556515325040745644761721413 : Int) * 78304822950732950677951086592) * (31321929180293180271180434636800 : Int) = (-6667929091543407618719447971413 : Int) * 78304822950732950677951086592 * 31321929180293180271180434636800 := by decide +kernel
  have hBridge259 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) = N3.frac (-6667929091543407618719447971413) (31321929180293180271180434636800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge239 hBridge249).trans (N3.add hInt255 hInt256 hInt257 hInt258)
  have hInt260 : (3011723959643575026075041792 : Int) ≠ 0 := by decide +kernel
  have hInt261 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt262 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt263 : ((-559843511434272492054478125 : Int) * 250575433442345442169443477094400 + (-6764452122536441768495579600403 : Int) * 3011723959643575026075041792) * (250575433442345442169443477094400 : Int) = (-53343432273867913107428159600403 : Int) * 3011723959643575026075041792 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge264 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) = N3.frac (-53343432273867913107428159600403) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge244 hBridge254).trans (N3.add hInt260 hInt261 hInt262 hInt263)
  have hBridge265 : q11EdgeS005G010082P05.g.lo = N3.frac (13710802789) (1099511627776) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge266 : q11EdgeS005G010082P05.g.hi = N3.frac (13710802793) (1099511627776) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge267 : q11EdgeS005G010082P05.l.lo = N3.frac (144538987867) (1099511627776) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge268 : q11EdgeS005G010082P05.l.hi = N3.frac (289077975751) (2199023255552) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge269 : q11EdgeS005G010082P05.a.lo = N3.frac (5828911679) (68719476736) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge270 : q11EdgeS005G010082P05.a.hi = N3.frac (46631293433) (549755813888) := by simp only [q11EdgeS005G010082P05, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge271 : (q11EdgeS005G010082PE.getD 5 dflt).g.lo = q11EdgeS005G010082P05.g.lo := by rfl
  have hBridge272 : (q11EdgeS005G010082PE.getD 5 dflt).g.lo = N3.frac (13710802789) (1099511627776) := hBridge271.trans hBridge265
  have hBridge273 : (q11EdgeS005G010082PE.getD 5 dflt).g.hi = q11EdgeS005G010082P05.g.hi := by rfl
  have hBridge274 : (q11EdgeS005G010082PE.getD 5 dflt).g.hi = N3.frac (13710802793) (1099511627776) := hBridge273.trans hBridge266
  have hBridge275 : (q11EdgeS005G010082PE.getD 5 dflt).l.lo = q11EdgeS005G010082P05.l.lo := by rfl
  have hBridge276 : (q11EdgeS005G010082PE.getD 5 dflt).l.lo = N3.frac (144538987867) (1099511627776) := hBridge275.trans hBridge267
  have hBridge277 : (q11EdgeS005G010082PE.getD 5 dflt).l.hi = q11EdgeS005G010082P05.l.hi := by rfl
  have hBridge278 : (q11EdgeS005G010082PE.getD 5 dflt).l.hi = N3.frac (289077975751) (2199023255552) := hBridge277.trans hBridge268
  have hBridge279 : (q11EdgeS005G010082PE.getD 5 dflt).a.lo = q11EdgeS005G010082P05.a.lo := by rfl
  have hBridge280 : (q11EdgeS005G010082PE.getD 5 dflt).a.lo = N3.frac (5828911679) (68719476736) := hBridge279.trans hBridge269
  have hBridge281 : (q11EdgeS005G010082PE.getD 5 dflt).a.hi = q11EdgeS005G010082P05.a.hi := by rfl
  have hBridge282 : (q11EdgeS005G010082PE.getD 5 dflt).a.hi = N3.frac (46631293433) (549755813888) := hBridge281.trans hBridge270
  have hInt283 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt284 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt285 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt286 : (-2891299045384200000 : Int) * (289077975751 : Int) * (78304822950732950677951086592 : Int) = (-13059544927038487751227096875 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge287 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) = N3.frac (-13059544927038487751227096875) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge278).trans (N3.mul hInt283 hInt284 hInt285 hInt286)
  have hInt288 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt289 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt290 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt291 : (-2891299045384200000 : Int) * (144538987867 : Int) * (39152411475366475338975543296 : Int) = (-6529772463135243221148459375 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge292 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) = N3.frac (-6529772463135243221148459375) (39152411475366475338975543296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge276).trans (N3.mul hInt288 hInt289 hInt290 hInt291)
  have hInt293 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt294 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt295 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt296 : (-63884196662514170901 : Int) * (46631293433 : Int) * (250575433442345442169443477094400 : Int) = (-2979002720301177574805240993133 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge297 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi) = N3.frac (-2979002720301177574805240993133) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge282).trans (N3.mul hInt293 hInt294 hInt295 hInt296)
  have hInt298 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt299 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt300 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt301 : (-63884196662514170901 : Int) * (5828911679 : Int) * (31321929180293180271180434636800 : Int) = (-372375340029661672267840852779 : Int) * 455794058220536393800 * 68719476736 := by decide +kernel
  have hBridge302 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo) = N3.frac (-372375340029661672267840852779) (31321929180293180271180434636800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge280).trans (N3.mul hInt298 hInt299 hInt300 hInt301)
  have hInt303 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt304 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt305 : (19275033341718880166880267468800 : Int) ≠ 0 := by decide +kernel
  have hInt306 : ((-13059544927038487751227096875 : Int) * 250575433442345442169443477094400 + (-2979002720301177574805240993133 : Int) * 78304822950732950677951086592) * (19275033341718880166880267468800 : Int) = (-3443811268217256798363996230241 : Int) * 78304822950732950677951086592 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge307 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) = N3.frac (-3443811268217256798363996230241) (19275033341718880166880267468800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge287 hBridge297).trans (N3.add hInt303 hInt304 hInt305 hInt306)
  have hInt308 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt309 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt310 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt311 : ((-6529772463135243221148459375 : Int) * 31321929180293180271180434636800 + (-372375340029661672267840852779 : Int) * 39152411475366475338975543296) * (31321929180293180271180434636800 : Int) = (-5596193310537856249186608352779 : Int) * 39152411475366475338975543296 * 31321929180293180271180434636800 := by decide +kernel
  have hBridge312 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) = N3.frac (-5596193310537856249186608352779) (31321929180293180271180434636800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge292 hBridge302).trans (N3.add hInt308 hInt309 hInt310 hInt311)
  have hBridge313 : q11EdgeS005G010082P06.g.lo = N3.frac (-3992528695) (1099511627776) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge314 : q11EdgeS005G010082P06.g.hi = N3.frac (-998132173) (274877906944) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge315 : q11EdgeS005G010082P06.l.lo = N3.frac (281843194511) (2199023255552) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge316 : q11EdgeS005G010082P06.l.hi = N3.frac (281843194523) (2199023255552) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge317 : q11EdgeS005G010082P06.a.lo = N3.frac (-6862742045) (274877906944) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge318 : q11EdgeS005G010082P06.a.hi = N3.frac (-13725484089) (549755813888) := by simp only [q11EdgeS005G010082P06, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge319 : (q11EdgeS005G010082PE.getD 6 dflt).g.lo = q11EdgeS005G010082P06.g.lo := by rfl
  have hBridge320 : (q11EdgeS005G010082PE.getD 6 dflt).g.lo = N3.frac (-3992528695) (1099511627776) := hBridge319.trans hBridge313
  have hBridge321 : (q11EdgeS005G010082PE.getD 6 dflt).g.hi = q11EdgeS005G010082P06.g.hi := by rfl
  have hBridge322 : (q11EdgeS005G010082PE.getD 6 dflt).g.hi = N3.frac (-998132173) (274877906944) := hBridge321.trans hBridge314
  have hBridge323 : (q11EdgeS005G010082PE.getD 6 dflt).l.lo = q11EdgeS005G010082P06.l.lo := by rfl
  have hBridge324 : (q11EdgeS005G010082PE.getD 6 dflt).l.lo = N3.frac (281843194511) (2199023255552) := hBridge323.trans hBridge315
  have hBridge325 : (q11EdgeS005G010082PE.getD 6 dflt).l.hi = q11EdgeS005G010082P06.l.hi := by rfl
  have hBridge326 : (q11EdgeS005G010082PE.getD 6 dflt).l.hi = N3.frac (281843194523) (2199023255552) := hBridge325.trans hBridge316
  have hBridge327 : (q11EdgeS005G010082PE.getD 6 dflt).a.lo = q11EdgeS005G010082P06.a.lo := by rfl
  have hBridge328 : (q11EdgeS005G010082PE.getD 6 dflt).a.lo = N3.frac (-6862742045) (274877906944) := hBridge327.trans hBridge317
  have hBridge329 : (q11EdgeS005G010082PE.getD 6 dflt).a.hi = q11EdgeS005G010082P06.a.hi := by rfl
  have hBridge330 : (q11EdgeS005G010082PE.getD 6 dflt).a.hi = N3.frac (-13725484089) (549755813888) := hBridge329.trans hBridge318
  have hInt331 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt332 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt333 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt334 : (-2891299045384200000 : Int) * (281843194523 : Int) * (78304822950732950677951086592 : Int) = (-12732702488630988841730259375 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge335 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) = N3.frac (-12732702488630988841730259375) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge326).trans (N3.mul hInt331 hInt332 hInt333 hInt334)
  have hInt336 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt337 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt338 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt339 : (-2891299045384200000 : Int) * (281843194511 : Int) * (78304822950732950677951086592 : Int) = (-12732702488088870270720721875 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge340 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) = N3.frac (-12732702488088870270720721875) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge324).trans (N3.mul hInt336 hInt337 hInt338 hInt339)
  have hInt341 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt342 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt343 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt344 : (-63884196662514170901 : Int) * (-13725484089 : Int) * (250575433442345442169443477094400 : Int) = (876841524829885155438702294189 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge345 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi) = N3.frac (876841524829885155438702294189) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge330).trans (N3.mul hInt341 hInt342 hInt343 hInt344)
  have hInt346 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt347 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt348 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt349 : (-63884196662514170901 : Int) * (-6862742045 : Int) * (25057543344234544216944347709440 : Int) = (87684152489376935210121646509 : Int) * 455794058220536393800 * 274877906944 := by decide +kernel
  have hBridge350 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo) = N3.frac (87684152489376935210121646509) (25057543344234544216944347709440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge328).trans (N3.mul hInt346 hInt347 hInt348 hInt349)
  have hInt351 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt352 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt353 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt354 : ((-12732702488630988841730259375 : Int) * 250575433442345442169443477094400 + (876841524829885155438702294189 : Int) * 78304822950732950677951086592) * (250575433442345442169443477094400 : Int) = (-39867806438789279138098127705811 : Int) * 78304822950732950677951086592 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge355 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) = N3.frac (-39867806438789279138098127705811) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge335 hBridge345).trans (N3.add hInt351 hInt352 hInt353 hInt354)
  have hInt356 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt357 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt358 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt359 : ((-12732702488088870270720721875 : Int) * 25057543344234544216944347709440 + (87684152489376935210121646509 : Int) * 78304822950732950677951086592) * (25057543344234544216944347709440 : Int) = (-3986780643699061551420509353491 : Int) * 78304822950732950677951086592 * 25057543344234544216944347709440 := by decide +kernel
  have hBridge360 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) = N3.frac (-3986780643699061551420509353491) (25057543344234544216944347709440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge340 hBridge350).trans (N3.add hInt356 hInt357 hInt358 hInt359)
  have hBridge361 : q11EdgeS005G010082P07.g.lo = N3.frac (-5517721185) (274877906944) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge362 : q11EdgeS005G010082P07.g.hi = N3.frac (-11035442367) (549755813888) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge363 : q11EdgeS005G010082P07.l.lo = N3.frac (150503493383) (1099511627776) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge364 : q11EdgeS005G010082P07.l.hi = N3.frac (37625873349) (274877906944) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge365 : q11EdgeS005G010082P07.a.lo = N3.frac (-18438605989) (137438953472) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge366 : q11EdgeS005G010082P07.a.hi = N3.frac (-73754423955) (549755813888) := by simp only [q11EdgeS005G010082P07, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge367 : (q11EdgeS005G010082PE.getD 7 dflt).g.lo = q11EdgeS005G010082P07.g.lo := by rfl
  have hBridge368 : (q11EdgeS005G010082PE.getD 7 dflt).g.lo = N3.frac (-5517721185) (274877906944) := hBridge367.trans hBridge361
  have hBridge369 : (q11EdgeS005G010082PE.getD 7 dflt).g.hi = q11EdgeS005G010082P07.g.hi := by rfl
  have hBridge370 : (q11EdgeS005G010082PE.getD 7 dflt).g.hi = N3.frac (-11035442367) (549755813888) := hBridge369.trans hBridge362
  have hBridge371 : (q11EdgeS005G010082PE.getD 7 dflt).l.lo = q11EdgeS005G010082P07.l.lo := by rfl
  have hBridge372 : (q11EdgeS005G010082PE.getD 7 dflt).l.lo = N3.frac (150503493383) (1099511627776) := hBridge371.trans hBridge363
  have hBridge373 : (q11EdgeS005G010082PE.getD 7 dflt).l.hi = q11EdgeS005G010082P07.l.hi := by rfl
  have hBridge374 : (q11EdgeS005G010082PE.getD 7 dflt).l.hi = N3.frac (37625873349) (274877906944) := hBridge373.trans hBridge364
  have hBridge375 : (q11EdgeS005G010082PE.getD 7 dflt).a.lo = q11EdgeS005G010082P07.a.lo := by rfl
  have hBridge376 : (q11EdgeS005G010082PE.getD 7 dflt).a.lo = N3.frac (-18438605989) (137438953472) := hBridge375.trans hBridge365
  have hBridge377 : (q11EdgeS005G010082PE.getD 7 dflt).a.hi = q11EdgeS005G010082P07.a.hi := by rfl
  have hBridge378 : (q11EdgeS005G010082PE.getD 7 dflt).a.hi = N3.frac (-73754423955) (549755813888) := hBridge377.trans hBridge366
  have hInt379 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt380 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt381 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt382 : (-2891299045384200000 : Int) * (37625873349 : Int) * (9788102868841618834743885824 : Int) = (-1699807057745476753838840625 : Int) * 2278970291102681969 * 274877906944 := by decide +kernel
  have hBridge383 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) = N3.frac (-1699807057745476753838840625) (9788102868841618834743885824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge374).trans (N3.mul hInt379 hInt380 hInt381 hInt382)
  have hInt384 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt385 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt386 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt387 : (-2891299045384200000 : Int) * (150503493383 : Int) * (39152411475366475338975543296 : Int) = (-6799228230394611896761696875 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge388 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) = N3.frac (-6799228230394611896761696875) (39152411475366475338975543296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge372).trans (N3.mul hInt384 hInt385 hInt386 hInt387)
  have hInt389 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt390 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt391 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt392 : (-63884196662514170901 : Int) * (-73754423955 : Int) * (50115086688469088433888695418880 : Int) = (942348424934333243365535666691 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge393 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi) = N3.frac (942348424934333243365535666691) (50115086688469088433888695418880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge378).trans (N3.mul hInt389 hInt390 hInt391 hInt392)
  have hInt394 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt395 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt396 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt397 : (-63884196662514170901 : Int) * (-18438605989 : Int) * (62643858360586360542360869273600 : Int) = (1177935531183887603372548126089 : Int) * 455794058220536393800 * 137438953472 := by decide +kernel
  have hBridge398 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo) = N3.frac (1177935531183887603372548126089) (62643858360586360542360869273600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge376).trans (N3.mul hInt394 hInt395 hInt396 hInt397)
  have hInt399 : (9788102868841618834743885824 : Int) ≠ 0 := by decide +kernel
  have hInt400 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt401 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt402 : ((-1699807057745476753838840625 : Int) * 50115086688469088433888695418880 + (942348424934333243365535666691 : Int) * 9788102868841618834743885824) * (50115086688469088433888695418880 : Int) = (-7760663710722507736289328333309 : Int) * 9788102868841618834743885824 * 50115086688469088433888695418880 := by decide +kernel
  have hBridge403 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) = N3.frac (-7760663710722507736289328333309) (50115086688469088433888695418880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge383 hBridge393).trans (N3.add hInt399 hInt400 hInt401 hInt402)
  have hInt404 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt405 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt406 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt407 : ((-6799228230394611896761696875 : Int) * 62643858360586360542360869273600 + (1177935531183887603372548126089 : Int) * 39152411475366475338975543296) * (62643858360586360542360869273600 : Int) = (-9700829637447491431446166873911 : Int) * 39152411475366475338975543296 * 62643858360586360542360869273600 := by decide +kernel
  have hBridge408 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) = N3.frac (-9700829637447491431446166873911) (62643858360586360542360869273600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge388 hBridge398).trans (N3.add hInt404 hInt405 hInt406 hInt407)
  have hBridge409 : q11EdgeS005G010082P08.g.lo = N3.frac (-329231701) (8589934592) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge410 : q11EdgeS005G010082P08.g.hi = N3.frac (-42141657503) (1099511627776) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge411 : q11EdgeS005G010082P08.l.lo = N3.frac (345234155877) (2199023255552) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge412 : q11EdgeS005G010082P08.l.hi = N3.frac (86308539369) (549755813888) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge413 : q11EdgeS005G010082P08.a.lo = N3.frac (-132071098923) (549755813888) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge414 : q11EdgeS005G010082P08.a.hi = N3.frac (-66035549461) (274877906944) := by simp only [q11EdgeS005G010082P08, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge415 : (q11EdgeS005G010082PE.getD 8 dflt).g.lo = q11EdgeS005G010082P08.g.lo := by rfl
  have hBridge416 : (q11EdgeS005G010082PE.getD 8 dflt).g.lo = N3.frac (-329231701) (8589934592) := hBridge415.trans hBridge409
  have hBridge417 : (q11EdgeS005G010082PE.getD 8 dflt).g.hi = q11EdgeS005G010082P08.g.hi := by rfl
  have hBridge418 : (q11EdgeS005G010082PE.getD 8 dflt).g.hi = N3.frac (-42141657503) (1099511627776) := hBridge417.trans hBridge410
  have hBridge419 : (q11EdgeS005G010082PE.getD 8 dflt).l.lo = q11EdgeS005G010082P08.l.lo := by rfl
  have hBridge420 : (q11EdgeS005G010082PE.getD 8 dflt).l.lo = N3.frac (345234155877) (2199023255552) := hBridge419.trans hBridge411
  have hBridge421 : (q11EdgeS005G010082PE.getD 8 dflt).l.hi = q11EdgeS005G010082P08.l.hi := by rfl
  have hBridge422 : (q11EdgeS005G010082PE.getD 8 dflt).l.hi = N3.frac (86308539369) (549755813888) := hBridge421.trans hBridge412
  have hBridge423 : (q11EdgeS005G010082PE.getD 8 dflt).a.lo = q11EdgeS005G010082P08.a.lo := by rfl
  have hBridge424 : (q11EdgeS005G010082PE.getD 8 dflt).a.lo = N3.frac (-132071098923) (549755813888) := hBridge423.trans hBridge413
  have hBridge425 : (q11EdgeS005G010082PE.getD 8 dflt).a.hi = q11EdgeS005G010082P08.a.hi := by rfl
  have hBridge426 : (q11EdgeS005G010082PE.getD 8 dflt).a.hi = N3.frac (-66035549461) (274877906944) := hBridge425.trans hBridge414
  have hInt427 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt428 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt429 : (1505861979821787513037520896 : Int) ≠ 0 := by decide +kernel
  have hInt430 : (-2891299045384200000 : Int) * (86308539369 : Int) * (1505861979821787513037520896 : Int) = (-299932448901555701238665625 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge431 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) = N3.frac (-299932448901555701238665625) (1505861979821787513037520896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge422).trans (N3.mul hInt427 hInt428 hInt429 hInt430)
  have hInt432 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt433 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt434 : (6023447919287150052150083584 : Int) ≠ 0 := by decide +kernel
  have hInt435 : (-2891299045384200000 : Int) * (345234155877 : Int) * (6023447919287150052150083584 : Int) = (-1199729790049507452106903125 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge436 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) = N3.frac (-1199729790049507452106903125) (6023447919287150052150083584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge420).trans (N3.mul hInt432 hInt433 hInt434 hInt435)
  have hInt437 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt438 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt439 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt440 : (-63884196662514170901 : Int) * (-66035549461 : Int) * (125287716721172721084721738547200 : Int) = (4218628028483705657146392434361 : Int) * 455794058220536393800 * 274877906944 := by decide +kernel
  have hBridge441 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi) = N3.frac (4218628028483705657146392434361) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge426).trans (N3.mul hInt437 hInt438 hInt439 hInt440)
  have hInt442 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt443 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt444 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt445 : (-63884196662514170901 : Int) * (-132071098923 : Int) * (250575433442345442169443477094400 : Int) = (8437256057031295510955299039623 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge446 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo) = N3.frac (8437256057031295510955299039623) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge424).trans (N3.mul hInt442 hInt443 hInt444 hInt445)
  have hInt447 : (1505861979821787513037520896 : Int) ≠ 0 := by decide +kernel
  have hInt448 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt449 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt450 : ((-299932448901555701238665625 : Int) * 125287716721172721084721738547200 + (4218628028483705657146392434361 : Int) * 1505861979821787513037520896) * (125287716721172721084721738547200 : Int) = (-20735751720125728685910587565639 : Int) * 1505861979821787513037520896 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge451 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi)) = N3.frac (-20735751720125728685910587565639) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge431 hBridge441).trans (N3.add hInt447 hInt448 hInt449 hInt450)
  have hInt452 : (6023447919287150052150083584 : Int) ≠ 0 := by decide +kernel
  have hInt453 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt454 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt455 : ((-1199729790049507452106903125 : Int) * 250575433442345442169443477094400 + (8437256057031295510955299039623 : Int) * 6023447919287150052150083584) * (250575433442345442169443477094400 : Int) = (-41471503209028214496691870960377 : Int) * 6023447919287150052150083584 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge456 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo)) = N3.frac (-41471503209028214496691870960377) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge436 hBridge446).trans (N3.add hInt452 hInt453 hInt454 hInt455)
  have hBridge457 : q11EdgeS005G010082F00.g.lo = N3.frac (526536784063) (1099511627776) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge458 : q11EdgeS005G010082F00.g.hi = N3.frac (526536784067) (1099511627776) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge459 : q11EdgeS005G010082F00.l.lo = N3.frac (85240766335) (137438953472) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge460 : q11EdgeS005G010082F00.l.hi = N3.frac (681926130681) (1099511627776) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge461 : q11EdgeS005G010082F00.a.lo = N3.frac (31378584447) (34359738368) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge462 : q11EdgeS005G010082F00.a.hi = N3.frac (502057351153) (549755813888) := by simp only [q11EdgeS005G010082F00, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge463 : (q11EdgeS005G010082FE.getD 0 dflt).g.lo = q11EdgeS005G010082F00.g.lo := by rfl
  have hBridge464 : (q11EdgeS005G010082FE.getD 0 dflt).g.lo = N3.frac (526536784063) (1099511627776) := hBridge463.trans hBridge457
  have hBridge465 : (q11EdgeS005G010082FE.getD 0 dflt).g.hi = q11EdgeS005G010082F00.g.hi := by rfl
  have hBridge466 : (q11EdgeS005G010082FE.getD 0 dflt).g.hi = N3.frac (526536784067) (1099511627776) := hBridge465.trans hBridge458
  have hBridge467 : (q11EdgeS005G010082FE.getD 0 dflt).l.lo = q11EdgeS005G010082F00.l.lo := by rfl
  have hBridge468 : (q11EdgeS005G010082FE.getD 0 dflt).l.lo = N3.frac (85240766335) (137438953472) := hBridge467.trans hBridge459
  have hBridge469 : (q11EdgeS005G010082FE.getD 0 dflt).l.hi = q11EdgeS005G010082F00.l.hi := by rfl
  have hBridge470 : (q11EdgeS005G010082FE.getD 0 dflt).l.hi = N3.frac (681926130681) (1099511627776) := hBridge469.trans hBridge460
  have hBridge471 : (q11EdgeS005G010082FE.getD 0 dflt).a.lo = q11EdgeS005G010082F00.a.lo := by rfl
  have hBridge472 : (q11EdgeS005G010082FE.getD 0 dflt).a.lo = N3.frac (31378584447) (34359738368) := hBridge471.trans hBridge461
  have hBridge473 : (q11EdgeS005G010082FE.getD 0 dflt).a.hi = q11EdgeS005G010082F00.a.hi := by rfl
  have hBridge474 : (q11EdgeS005G010082FE.getD 0 dflt).a.hi = N3.frac (502057351153) (549755813888) := hBridge473.trans hBridge462
  have hInt475 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt476 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt477 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt478 : (-2891299045384200000 : Int) * (681926130681 : Int) * (39152411475366475338975543296 : Int) = (-30807068291570570610197503125 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge479 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) = N3.frac (-30807068291570570610197503125) (39152411475366475338975543296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge470).trans (N3.mul hInt475 hInt476 hInt477 hInt478)
  have hInt480 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt481 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt482 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt483 : (-2891299045384200000 : Int) * (85240766335 : Int) * (4894051434420809417371942912 : Int) = (-3850883536440674257826671875 : Int) * 2278970291102681969 * 137438953472 := by decide +kernel
  have hBridge484 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) = N3.frac (-3850883536440674257826671875) (4894051434420809417371942912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge468).trans (N3.mul hInt480 hInt481 hInt482 hInt483)
  have hInt485 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt486 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt487 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt488 : (-63884196662514170901 : Int) * (502057351153 : Int) * (250575433442345442169443477094400 : Int) = (-32073530556919187731882011398853 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge489 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi) = N3.frac (-32073530556919187731882011398853) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge474).trans (N3.mul hInt485 hInt486 hInt487 hInt488)
  have hInt490 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt491 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt492 : (15660964590146590135590217318400 : Int) ≠ 0 := by decide +kernel
  have hInt493 : (-63884196662514170901 : Int) * (31378584447 : Int) * (15660964590146590135590217318400 : Int) = (-2004595659803456470951218576747 : Int) * 455794058220536393800 * 34359738368 := by decide +kernel
  have hBridge494 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo) = N3.frac (-2004595659803456470951218576747) (15660964590146590135590217318400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge472).trans (N3.mul hInt490 hInt491 hInt492 hInt493)
  have hInt495 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt496 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt497 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt498 : ((-30807068291570570610197503125 : Int) * 250575433442345442169443477094400 + (-32073530556919187731882011398853 : Int) * 39152411475366475338975543296) * (250575433442345442169443477094400 : Int) = (-229238767622970839637146031398853 : Int) * 39152411475366475338975543296 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge499 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) = N3.frac (-229238767622970839637146031398853) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge479 hBridge489).trans (N3.add hInt495 hInt496 hInt497 hInt498)
  have hInt500 : (4894051434420809417371942912 : Int) ≠ 0 := by decide +kernel
  have hInt501 : (15660964590146590135590217318400 : Int) ≠ 0 := by decide +kernel
  have hInt502 : (15660964590146590135590217318400 : Int) ≠ 0 := by decide +kernel
  have hInt503 : ((-3850883536440674257826671875 : Int) * 15660964590146590135590217318400 + (-2004595659803456470951218576747 : Int) * 4894051434420809417371942912) * (15660964590146590135590217318400 : Int) = (-14327422976413614095996568576747 : Int) * 4894051434420809417371942912 * 15660964590146590135590217318400 := by decide +kernel
  have hBridge504 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) = N3.frac (-14327422976413614095996568576747) (15660964590146590135590217318400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge484 hBridge494).trans (N3.add hInt500 hInt501 hInt502 hInt503)
  have hBridge505 : q11EdgeS005G010082F01.g.lo = N3.frac (1426269549409) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge506 : q11EdgeS005G010082F01.g.hi = N3.frac (1426269549415) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge507 : q11EdgeS005G010082F01.l.lo = N3.frac (275086843239) (274877906944) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge508 : q11EdgeS005G010082F01.l.hi = N3.frac (1100347372957) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge509 : q11EdgeS005G010082F01.a.lo = N3.frac (1253271387423) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge510 : q11EdgeS005G010082F01.a.hi = N3.frac (1253271387425) (1099511627776) := by simp only [q11EdgeS005G010082F01, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge511 : (q11EdgeS005G010082FE.getD 1 dflt).g.lo = q11EdgeS005G010082F01.g.lo := by rfl
  have hBridge512 : (q11EdgeS005G010082FE.getD 1 dflt).g.lo = N3.frac (1426269549409) (1099511627776) := hBridge511.trans hBridge505
  have hBridge513 : (q11EdgeS005G010082FE.getD 1 dflt).g.hi = q11EdgeS005G010082F01.g.hi := by rfl
  have hBridge514 : (q11EdgeS005G010082FE.getD 1 dflt).g.hi = N3.frac (1426269549415) (1099511627776) := hBridge513.trans hBridge506
  have hBridge515 : (q11EdgeS005G010082FE.getD 1 dflt).l.lo = q11EdgeS005G010082F01.l.lo := by rfl
  have hBridge516 : (q11EdgeS005G010082FE.getD 1 dflt).l.lo = N3.frac (275086843239) (274877906944) := hBridge515.trans hBridge507
  have hBridge517 : (q11EdgeS005G010082FE.getD 1 dflt).l.hi = q11EdgeS005G010082F01.l.hi := by rfl
  have hBridge518 : (q11EdgeS005G010082FE.getD 1 dflt).l.hi = N3.frac (1100347372957) (1099511627776) := hBridge517.trans hBridge508
  have hBridge519 : (q11EdgeS005G010082FE.getD 1 dflt).a.lo = q11EdgeS005G010082F01.a.lo := by rfl
  have hBridge520 : (q11EdgeS005G010082FE.getD 1 dflt).a.lo = N3.frac (1253271387423) (1099511627776) := hBridge519.trans hBridge509
  have hBridge521 : (q11EdgeS005G010082FE.getD 1 dflt).a.hi = q11EdgeS005G010082F01.a.hi := by rfl
  have hBridge522 : (q11EdgeS005G010082FE.getD 1 dflt).a.hi = N3.frac (1253271387425) (1099511627776) := hBridge521.trans hBridge510
  have hInt523 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt524 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt525 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt526 : (-2891299045384200000 : Int) * (1100347372957 : Int) * (39152411475366475338975543296 : Int) = (-49709895453462287293048115625 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge527 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) = N3.frac (-49709895453462287293048115625) (39152411475366475338975543296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge518).trans (N3.mul hInt523 hInt524 hInt525 hInt526)
  have hInt528 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt529 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt530 : (20349486213807939365371904 : Int) ≠ 0 := by decide +kernel
  have hInt531 : (-2891299045384200000 : Int) * (275086843239 : Int) * (20349486213807939365371904 : Int) = (-25836743998657541967496875 : Int) * 2278970291102681969 * 274877906944 := by decide +kernel
  have hBridge532 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) = N3.frac (-25836743998657541967496875) (20349486213807939365371904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge516).trans (N3.mul hInt528 hInt529 hInt530 hInt531)
  have hInt533 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt534 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt535 : (20046034675387635373555478167552 : Int) ≠ 0 := by decide +kernel
  have hInt536 : (-63884196662514170901 : Int) * (1253271387425 : Int) * (20046034675387635373555478167552 : Int) = (-3202569431430427578152793292797 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge537 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi) = N3.frac (-3202569431430427578152793292797) (20046034675387635373555478167552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge522).trans (N3.mul hInt533 hInt534 hInt535 hInt536)
  have hInt538 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt539 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt540 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt541 : (-63884196662514170901 : Int) * (1253271387423 : Int) * (501150866884690884338886954188800 : Int) = (-80064235785632921060494803978123 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge542 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo) = N3.frac (-80064235785632921060494803978123) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge520).trans (N3.mul hInt538 hInt539 hInt540 hInt541)
  have hInt543 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt544 : (20046034675387635373555478167552 : Int) ≠ 0 := by decide +kernel
  have hInt545 : (20046034675387635373555478167552 : Int) ≠ 0 := by decide +kernel
  have hInt546 : ((-49709895453462287293048115625 : Int) * 20046034675387635373555478167552 + (-3202569431430427578152793292797 : Int) * 39152411475366475338975543296) * (20046034675387635373555478167552 : Int) = (-28654035903603118672193428492797 : Int) * 39152411475366475338975543296 * 20046034675387635373555478167552 := by decide +kernel
  have hBridge547 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) = N3.frac (-28654035903603118672193428492797) (20046034675387635373555478167552) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge527 hBridge537).trans (N3.add hInt543 hInt544 hInt545 hInt546)
  have hInt548 : (20349486213807939365371904 : Int) ≠ 0 := by decide +kernel
  have hInt549 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt550 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt551 : ((-25836743998657541967496875 : Int) * 501150866884690884338886954188800 + (-80064235785632921060494803978123 : Int) * 20349486213807939365371904) * (501150866884690884338886954188800 : Int) = (-716350897589371938602433843978123 : Int) * 20349486213807939365371904 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge552 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) = N3.frac (-716350897589371938602433843978123) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge532 hBridge542).trans (N3.add hInt548 hInt549 hInt550 hInt551)
  have hBridge553 : q11EdgeS005G010082F02.g.lo = N3.frac (2695416535689) (1099511627776) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge554 : q11EdgeS005G010082F02.g.hi = N3.frac (2695416535695) (1099511627776) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge555 : q11EdgeS005G010082F02.l.lo = N3.frac (2848870422621) (2199023255552) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge556 : q11EdgeS005G010082F02.l.hi = N3.frac (2848870422623) (2199023255552) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge557 : q11EdgeS005G010082F02.a.lo = N3.frac (1379285122395) (1099511627776) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge558 : q11EdgeS005G010082F02.a.hi = N3.frac (1379285122397) (1099511627776) := by simp only [q11EdgeS005G010082F02, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge559 : (q11EdgeS005G010082FE.getD 2 dflt).g.lo = q11EdgeS005G010082F02.g.lo := by rfl
  have hBridge560 : (q11EdgeS005G010082FE.getD 2 dflt).g.lo = N3.frac (2695416535689) (1099511627776) := hBridge559.trans hBridge553
  have hBridge561 : (q11EdgeS005G010082FE.getD 2 dflt).g.hi = q11EdgeS005G010082F02.g.hi := by rfl
  have hBridge562 : (q11EdgeS005G010082FE.getD 2 dflt).g.hi = N3.frac (2695416535695) (1099511627776) := hBridge561.trans hBridge554
  have hBridge563 : (q11EdgeS005G010082FE.getD 2 dflt).l.lo = q11EdgeS005G010082F02.l.lo := by rfl
  have hBridge564 : (q11EdgeS005G010082FE.getD 2 dflt).l.lo = N3.frac (2848870422621) (2199023255552) := hBridge563.trans hBridge555
  have hBridge565 : (q11EdgeS005G010082FE.getD 2 dflt).l.hi = q11EdgeS005G010082F02.l.hi := by rfl
  have hBridge566 : (q11EdgeS005G010082FE.getD 2 dflt).l.hi = N3.frac (2848870422623) (2199023255552) := hBridge565.trans hBridge556
  have hBridge567 : (q11EdgeS005G010082FE.getD 2 dflt).a.lo = q11EdgeS005G010082F02.a.lo := by rfl
  have hBridge568 : (q11EdgeS005G010082FE.getD 2 dflt).a.lo = N3.frac (1379285122395) (1099511627776) := hBridge567.trans hBridge557
  have hBridge569 : (q11EdgeS005G010082FE.getD 2 dflt).a.hi = q11EdgeS005G010082F02.a.hi := by rfl
  have hBridge570 : (q11EdgeS005G010082FE.getD 2 dflt).a.hi = N3.frac (1379285122397) (1099511627776) := hBridge569.trans hBridge558
  have hInt571 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt572 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt573 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt574 : (-2891299045384200000 : Int) * (2848870422623 : Int) * (78304822950732950677951086592 : Int) = (-128702130208643161115730571875 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge575 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) = N3.frac (-128702130208643161115730571875) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge566).trans (N3.mul hInt571 hInt572 hInt573 hInt574)
  have hInt576 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt577 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt578 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt579 : (-2891299045384200000 : Int) * (2848870422621 : Int) * (78304822950732950677951086592 : Int) = (-128702130208552808020562315625 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge580 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) = N3.frac (-128702130208552808020562315625) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge564).trans (N3.mul hInt576 hInt577 hInt578 hInt579)
  have hInt581 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt582 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt583 : (1041893694146966495507041484800 : Int) ≠ 0 := by decide +kernel
  have hInt584 : (-63884196662514170901 : Int) * (1379285122397 : Int) * (1041893694146966495507041484800 : Int) = (-183190274455072509590296799937 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge585 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi) = N3.frac (-183190274455072509590296799937) (1041893694146966495507041484800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge570).trans (N3.mul hInt581 hInt582 hInt583 hInt584)
  have hInt586 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt587 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt588 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt589 : (-63884196662514170901 : Int) * (1379285122395 : Int) * (100230173376938176867777390837760 : Int) = (-17622904402552421743921546485579 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge590 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo) = N3.frac (-17622904402552421743921546485579) (100230173376938176867777390837760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge568).trans (N3.mul hInt586 hInt587 hInt588 hInt589)
  have hInt591 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt592 : (1041893694146966495507041484800 : Int) ≠ 0 := by decide +kernel
  have hInt593 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt594 : ((-128702130208643161115730571875 : Int) * 1041893694146966495507041484800 + (-183190274455072509590296799937 : Int) * 78304822950732950677951086592) * (501150866884690884338886954188800 : Int) = (-911808155348206108253608420769697 : Int) * 78304822950732950677951086592 * 1041893694146966495507041484800 := by decide +kernel
  have hBridge595 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) = N3.frac (-911808155348206108253608420769697) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge575 hBridge585).trans (N3.add hInt591 hInt592 hInt593 hInt594)
  have hInt596 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt597 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt598 : (7710013336687552066752106987520 : Int) ≠ 0 := by decide +kernel
  have hInt599 : ((-128702130208552808020562315625 : Int) * 100230173376938176867777390837760 + (-17622904402552421743921546485579 : Int) * 78304822950732950677951086592) * (7710013336687552066752106987520 : Int) = (-14027817774576924308480100806583 : Int) * 78304822950732950677951086592 * 100230173376938176867777390837760 := by decide +kernel
  have hBridge600 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) = N3.frac (-14027817774576924308480100806583) (7710013336687552066752106987520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge580 hBridge590).trans (N3.add hInt596 hInt597 hInt598 hInt599)
  have hBridge601 : q11EdgeS005G010082F03.g.lo = N3.frac (1063202970081) (274877906944) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge602 : q11EdgeS005G010082F03.g.hi = N3.frac (4252811880423) (1099511627776) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge603 : q11EdgeS005G010082F03.l.lo = N3.frac (1681200869061) (1099511627776) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge604 : q11EdgeS005G010082F03.l.hi = N3.frac (3362401738165) (2199023255552) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge605 : q11EdgeS005G010082F03.a.lo = N3.frac (1453478625257) (1099511627776) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge606 : q11EdgeS005G010082F03.a.hi = N3.frac (1453478625259) (1099511627776) := by simp only [q11EdgeS005G010082F03, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge607 : (q11EdgeS005G010082FE.getD 3 dflt).g.lo = q11EdgeS005G010082F03.g.lo := by rfl
  have hBridge608 : (q11EdgeS005G010082FE.getD 3 dflt).g.lo = N3.frac (1063202970081) (274877906944) := hBridge607.trans hBridge601
  have hBridge609 : (q11EdgeS005G010082FE.getD 3 dflt).g.hi = q11EdgeS005G010082F03.g.hi := by rfl
  have hBridge610 : (q11EdgeS005G010082FE.getD 3 dflt).g.hi = N3.frac (4252811880423) (1099511627776) := hBridge609.trans hBridge602
  have hBridge611 : (q11EdgeS005G010082FE.getD 3 dflt).l.lo = q11EdgeS005G010082F03.l.lo := by rfl
  have hBridge612 : (q11EdgeS005G010082FE.getD 3 dflt).l.lo = N3.frac (1681200869061) (1099511627776) := hBridge611.trans hBridge603
  have hBridge613 : (q11EdgeS005G010082FE.getD 3 dflt).l.hi = q11EdgeS005G010082F03.l.hi := by rfl
  have hBridge614 : (q11EdgeS005G010082FE.getD 3 dflt).l.hi = N3.frac (3362401738165) (2199023255552) := hBridge613.trans hBridge604
  have hBridge615 : (q11EdgeS005G010082FE.getD 3 dflt).a.lo = q11EdgeS005G010082F03.a.lo := by rfl
  have hBridge616 : (q11EdgeS005G010082FE.getD 3 dflt).a.lo = N3.frac (1453478625257) (1099511627776) := hBridge615.trans hBridge605
  have hBridge617 : (q11EdgeS005G010082FE.getD 3 dflt).a.hi = q11EdgeS005G010082F03.a.hi := by rfl
  have hBridge618 : (q11EdgeS005G010082FE.getD 3 dflt).a.hi = N3.frac (1453478625259) (1099511627776) := hBridge617.trans hBridge606
  have hInt619 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt620 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt621 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt622 : (-2891299045384200000 : Int) * (3362401738165 : Int) * (78304822950732950677951086592 : Int) = (-151901702121166239066062390625 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge623 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) = N3.frac (-151901702121166239066062390625) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge614).trans (N3.mul hInt619 hInt620 hInt621 hInt622)
  have hInt624 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt625 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt626 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt627 : (-2891299045384200000 : Int) * (1681200869061 : Int) * (39152411475366475338975543296 : Int) = (-75950851059611823759972440625 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge628 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) = N3.frac (-75950851059611823759972440625) (39152411475366475338975543296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge612).trans (N3.mul hInt624 hInt625 hInt626 hInt627)
  have hInt629 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt630 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt631 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt632 : (-63884196662514170901 : Int) * (1453478625259 : Int) * (501150866884690884338886954188800 : Int) = (-92854314340806693099791661388359 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge633 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi) = N3.frac (-92854314340806693099791661388359) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge618).trans (N3.mul hInt629 hInt630 hInt631 hInt632)
  have hInt634 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt635 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt636 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt637 : (-63884196662514170901 : Int) * (1453478625257 : Int) * (501150866884690884338886954188800 : Int) = (-92854314340678924706466633046557 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge638 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo) = N3.frac (-92854314340678924706466633046557) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge616).trans (N3.mul hInt634 hInt635 hInt636 hInt637)
  have hInt639 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt640 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt641 : (38550066683437760333760534937600 : Int) ≠ 0 := by decide +kernel
  have hInt642 : ((-151901702121166239066062390625 : Int) * 501150866884690884338886954188800 + (-92854314340806693099791661388359 : Int) * 78304822950732950677951086592) * (38550066683437760333760534937600 : Int) = (-81925015993559278701737766260643 : Int) * 78304822950732950677951086592 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge643 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)) = N3.frac (-81925015993559278701737766260643) (38550066683437760333760534937600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge623 hBridge633).trans (N3.add hInt639 hInt640 hInt641 hInt642)
  have hInt644 : (39152411475366475338975543296 : Int) ≠ 0 := by decide +kernel
  have hInt645 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt646 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt647 : ((-75950851059611823759972440625 : Int) * 501150866884690884338886954188800 + (-92854314340678924706466633046557 : Int) * 39152411475366475338975543296) * (501150866884690884338886954188800 : Int) = (-1065025207903710268834113873046557 : Int) * 39152411475366475338975543296 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge648 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)) = N3.frac (-1065025207903710268834113873046557) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge628 hBridge638).trans (N3.add hInt644 hInt645 hInt646 hInt647)
  have hBridge649 : q11EdgeS005G010082F04.g.lo = N3.frac (3021278736027) (549755813888) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge650 : q11EdgeS005G010082F04.g.hi = N3.frac (6042557472063) (1099511627776) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge651 : q11EdgeS005G010082F04.l.lo = N3.frac (1891918773641) (1099511627776) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge652 : q11EdgeS005G010082F04.l.hi = N3.frac (945959386821) (549755813888) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge653 : q11EdgeS005G010082F04.a.lo = N3.frac (1501954572445) (1099511627776) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge654 : q11EdgeS005G010082F04.a.hi = N3.frac (1501954572447) (1099511627776) := by simp only [q11EdgeS005G010082F04, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge655 : (q11EdgeS005G010082FE.getD 4 dflt).g.lo = q11EdgeS005G010082F04.g.lo := by rfl
  have hBridge656 : (q11EdgeS005G010082FE.getD 4 dflt).g.lo = N3.frac (3021278736027) (549755813888) := hBridge655.trans hBridge649
  have hBridge657 : (q11EdgeS005G010082FE.getD 4 dflt).g.hi = q11EdgeS005G010082F04.g.hi := by rfl
  have hBridge658 : (q11EdgeS005G010082FE.getD 4 dflt).g.hi = N3.frac (6042557472063) (1099511627776) := hBridge657.trans hBridge650
  have hBridge659 : (q11EdgeS005G010082FE.getD 4 dflt).l.lo = q11EdgeS005G010082F04.l.lo := by rfl
  have hBridge660 : (q11EdgeS005G010082FE.getD 4 dflt).l.lo = N3.frac (1891918773641) (1099511627776) := hBridge659.trans hBridge651
  have hBridge661 : (q11EdgeS005G010082FE.getD 4 dflt).l.hi = q11EdgeS005G010082F04.l.hi := by rfl
  have hBridge662 : (q11EdgeS005G010082FE.getD 4 dflt).l.hi = N3.frac (945959386821) (549755813888) := hBridge661.trans hBridge652
  have hBridge663 : (q11EdgeS005G010082FE.getD 4 dflt).a.lo = q11EdgeS005G010082F04.a.lo := by rfl
  have hBridge664 : (q11EdgeS005G010082FE.getD 4 dflt).a.lo = N3.frac (1501954572445) (1099511627776) := hBridge663.trans hBridge653
  have hBridge665 : (q11EdgeS005G010082FE.getD 4 dflt).a.hi = q11EdgeS005G010082F04.a.hi := by rfl
  have hBridge666 : (q11EdgeS005G010082FE.getD 4 dflt).a.hi = N3.frac (1501954572447) (1099511627776) := hBridge665.trans hBridge654
  have hInt667 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt668 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt669 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt670 : (-2891299045384200000 : Int) * (945959386821 : Int) * (19576205737683237669487771648 : Int) = (-42735179251371570036900440625 : Int) * 2278970291102681969 * 549755813888 := by decide +kernel
  have hBridge671 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.hi) = N3.frac (-42735179251371570036900440625) (19576205737683237669487771648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge662).trans (N3.mul hInt667 hInt668 hInt669 hInt670)
  have hInt672 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt673 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt674 : (3011723959643575026075041792 : Int) ≠ 0 := by decide +kernel
  have hInt675 : (-2891299045384200000 : Int) * (1891918773641 : Int) * (3011723959643575026075041792 : Int) = (-6574642961745997194324365625 : Int) * 2278970291102681969 * 1099511627776 := by decide +kernel
  have hBridge676 : (q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.lo) = N3.frac (-6574642961745997194324365625) (3011723959643575026075041792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge660).trans (N3.mul hInt672 hInt673 hInt674 hInt675)
  have hInt677 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt678 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt679 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt680 : (-63884196662514170901 : Int) * (1501954572447 : Int) * (501150866884690884338886954188800 : Int) = (-95951161284366535907690143764747 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge681 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.hi) = N3.frac (-95951161284366535907690143764747) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge666).trans (N3.mul hInt677 hInt678 hInt679 hInt680)
  have hInt682 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt683 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt684 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt685 : (-63884196662514170901 : Int) * (1501954572445 : Int) * (100230173376938176867777390837760 : Int) = (-19190232256847753502873023084589 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge686 : (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.lo) = N3.frac (-19190232256847753502873023084589) (100230173376938176867777390837760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge664).trans (N3.mul hInt682 hInt683 hInt684 hInt685)
  have hInt687 : (19576205737683237669487771648 : Int) ≠ 0 := by decide +kernel
  have hInt688 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt689 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt690 : ((-42735179251371570036900440625 : Int) * 501150866884690884338886954188800 + (-95951161284366535907690143764747 : Int) * 19576205737683237669487771648) * (501150866884690884338886954188800 : Int) = (-1189971750119478728852341423764747 : Int) * 19576205737683237669487771648 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge691 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.hi)) = N3.frac (-1189971750119478728852341423764747) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge671 hBridge681).trans (N3.add hInt687 hInt688 hInt689 hInt690)
  have hInt692 : (3011723959643575026075041792 : Int) ≠ 0 := by decide +kernel
  have hInt693 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt694 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt695 : ((-6574642961745997194324365625 : Int) * 100230173376938176867777390837760 + (-19190232256847753502873023084589 : Int) * 3011723959643575026075041792) * (100230173376938176867777390837760 : Int) = (-237994350023754540129987911084589 : Int) * 3011723959643575026075041792 * 100230173376938176867777390837760 := by decide +kernel
  have hBridge696 : ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.lo)) = N3.frac (-237994350023754540129987911084589) (100230173376938176867777390837760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge676 hBridge686).trans (N3.add hInt692 hInt693 hInt694 hInt695)
  have hBridge697 : q11EdgeS005G010082E0.g.lo = N3.frac (61313174379) (274877906944) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge698 : q11EdgeS005G010082E0.g.hi = N3.frac (15328293595) (68719476736) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge699 : q11EdgeS005G010082E0.l.lo = N3.frac (884484231983) (2199023255552) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge700 : q11EdgeS005G010082E0.l.hi = N3.frac (884484231985) (2199023255552) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge701 : q11EdgeS005G010082E0.a.lo = N3.frac (388894317173) (549755813888) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge702 : q11EdgeS005G010082E0.a.hi = N3.frac (194447158587) (274877906944) := by simp only [q11EdgeS005G010082E0, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt703 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt704 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt705 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt706 : (-2891299045384200000 : Int) * (884484231985 : Int) * (78304822950732950677951086592 : Int) = (-39957943993681371816463078125 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge707 : (q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) = N3.frac (-39957943993681371816463078125) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge700).trans (N3.mul hInt703 hInt704 hInt705 hInt706)
  have hInt708 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt709 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt710 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt711 : (-2891299045384200000 : Int) * (884484231983 : Int) * (78304822950732950677951086592 : Int) = (-39957943993591018721294821875 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge712 : (q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) = N3.frac (-39957943993591018721294821875) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge699).trans (N3.mul hInt708 hInt709 hInt710 hInt711)
  have hInt713 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt714 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt715 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt716 : (-63884196662514170901 : Int) * (194447158587 : Int) * (125287716721172721084721738547200 : Int) = (-12422100519638989107321567676887 : Int) * 455794058220536393800 * 274877906944 := by decide +kernel
  have hBridge717 : (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi) = N3.frac (-12422100519638989107321567676887) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge702).trans (N3.mul hInt713 hInt714 hInt715 hInt716)
  have hInt718 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt719 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt720 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt721 : (-63884196662514170901 : Int) * (388894317173 : Int) * (250575433442345442169443477094400 : Int) = (-24844201039214094017980621182873 : Int) * 455794058220536393800 * 549755813888 := by decide +kernel
  have hBridge722 : (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo) = N3.frac (-24844201039214094017980621182873) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge701).trans (N3.mul hInt718 hInt719 hInt720 hInt721)
  have hInt723 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt724 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt725 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt726 : ((-39957943993681371816463078125 : Int) * 125287716721172721084721738547200 + (-12422100519638989107321567676887 : Int) * 78304822950732950677951086592) * (125287716721172721084721738547200 : Int) = (-76354810909529184013662492676887 : Int) * 78304822950732950677951086592 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge727 : ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)) = N3.frac (-76354810909529184013662492676887) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge707 hBridge717).trans (N3.add hInt723 hInt724 hInt725 hInt726)
  have hInt728 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt729 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt730 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt731 : ((-39957943993591018721294821875 : Int) * 250575433442345442169443477094400 + (-24844201039214094017980621182873 : Int) * 78304822950732950677951086592) * (250575433442345442169443477094400 : Int) = (-152709621818705353926124051182873 : Int) * 78304822950732950677951086592 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge732 : ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)) = N3.frac (-152709621818705353926124051182873) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge712 hBridge722).trans (N3.add hInt728 hInt729 hInt730 hInt731)
  have hBridge733 : q11EdgeS005G010082E2.g.lo = N3.frac (-271123990309) (1099511627776) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge734 : q11EdgeS005G010082E2.g.hi = N3.frac (-8472624697) (34359738368) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge735 : q11EdgeS005G010082E2.l.lo = N3.frac (938943774217) (2199023255552) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge736 : q11EdgeS005G010082E2.l.hi = N3.frac (938943774219) (2199023255552) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge737 : q11EdgeS005G010082E2.a.lo = N3.frac (-808739499139) (1099511627776) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge738 : q11EdgeS005G010082E2.a.hi = N3.frac (-808739499137) (1099511627776) := by simp only [q11EdgeS005G010082E2, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt739 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt740 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt741 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt742 : (-2891299045384200000 : Int) * (938943774219 : Int) * (78304822950732950677951086592 : Int) = (-42418238094825508107967809375 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge743 : (q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) = N3.frac (-42418238094825508107967809375) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge736).trans (N3.mul hInt739 hInt740 hInt741 hInt742)
  have hInt744 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt745 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt746 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt747 : (-2891299045384200000 : Int) * (938943774217 : Int) * (78304822950732950677951086592 : Int) = (-42418238094735155012799553125 : Int) * 2278970291102681969 * 2199023255552 := by decide +kernel
  have hBridge748 : (q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) = N3.frac (-42418238094735155012799553125) (78304822950732950677951086592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge735).trans (N3.mul hInt744 hInt745 hInt746 hInt747)
  have hInt749 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt750 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt751 : (13544618023910564441591539302400 : Int) ≠ 0 := by decide +kernel
  have hInt752 : (-63884196662514170901 : Int) * (-808739499137 : Int) * (13544618023910564441591539302400 : Int) = (1396369546259765340476744865201 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge753 : (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi) = N3.frac (1396369546259765340476744865201) (13544618023910564441591539302400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge738).trans (N3.mul hInt749 hInt750 hInt751 hInt752)
  have hInt754 : (455794058220536393800 : Int) ≠ 0 := by decide +kernel
  have hInt755 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt756 : (38550066683437760333760534937600 : Int) ≠ 0 := by decide +kernel
  have hInt757 : (-63884196662514170901 : Int) * (-808739499139 : Int) * (38550066683437760333760534937600 : Int) = (3974282554749160460843429873403 : Int) * 455794058220536393800 * 1099511627776 := by decide +kernel
  have hBridge758 : (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo) = N3.frac (3974282554749160460843429873403) (38550066683437760333760534937600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge737).trans (N3.mul hInt754 hInt755 hInt756 hInt757)
  have hInt759 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt760 : (13544618023910564441591539302400 : Int) ≠ 0 := by decide +kernel
  have hInt761 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt762 : ((-42418238094825508107967809375 : Int) * 13544618023910564441591539302400 + (1396369546259765340476744865201 : Int) * 78304822950732950677951086592) * (501150866884690884338886954188800 : Int) = (-219811050595271934293354419987563 : Int) * 78304822950732950677951086592 * 13544618023910564441591539302400 := by decide +kernel
  have hBridge763 : ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi)) = N3.frac (-219811050595271934293354419987563) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge743 hBridge753).trans (N3.add hInt759 hInt760 hInt761 hInt762)
  have hInt764 : (78304822950732950677951086592 : Int) ≠ 0 := by decide +kernel
  have hInt765 : (38550066683437760333760534937600 : Int) ≠ 0 := by decide +kernel
  have hInt766 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt767 : ((-42418238094735155012799553125 : Int) * 38550066683437760333760534937600 + (3974282554749160460843429873403 : Int) * 78304822950732950677951086592) * (501150866884690884338886954188800 : Int) = (-219811050594565906090952551645761 : Int) * 78304822950732950677951086592 * 38550066683437760333760534937600 := by decide +kernel
  have hBridge768 : ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo)) = N3.frac (-219811050594565906090952551645761) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge748 hBridge758).trans (N3.add hInt764 hInt765 hInt766 hInt767)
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
  have hInt795 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt796 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt797 : (3132192918029318027118043463680 : Int) ≠ 0 := by decide +kernel
  have hInt798 : ((-57182973860224106811979093774779 : Int) * 125287716721172721084721738547200 - (-48160746004546359033367150083219 : Int) * 125287716721172721084721738547200) * (3132192918029318027118043463680 : Int) = (-225555696391943694465298592289 : Int) * 125287716721172721084721738547200 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge799 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))) = N3.frac (-225555696391943694465298592289) (3132192918029318027118043463680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge120).trans (N3.sub hInt795 hInt796 hInt797 hInt798)
  have hInt800 : (19275033341718880166880267468800 : Int) ≠ 0 := by decide +kernel
  have hInt801 : (6772309011955282220795769651200 : Int) ≠ 0 := by decide +kernel
  have hInt802 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt803 : ((-8797380593853476886365942567589 : Int) * 6772309011955282220795769651200 - (-2603283567822857626160411738847 : Int) * 19275033341718880166880267468800) * (125287716721172721084721738547200 : Int) = (-9022227855324733677411009520659 : Int) * 19275033341718880166880267468800 * 6772309011955282220795769651200 := by decide +kernel
  have hBridge804 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))) = N3.frac (-9022227855324733677411009520659) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge115).trans (N3.sub hInt800 hInt801 hInt802 hInt803)
  have hInt805 : 0 < (1 : Int) := by decide +kernel
  have hInt806 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt807 : (0 : Int) * 93750000000 ≤ (7 : Int) * 1 := by decide +kernel
  have hBridge808 : (0 : Rat) ≤ (q11RhoPQ 0) := by simpa only [hBridge1, hBridge794] using N3.le hInt805 hInt806 hInt807
  have hInt809 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt810 : (3132192918029318027118043463680 : Int) ≠ 0 := by decide +kernel
  have hInt811 : (97881028688416188347438858240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt812 : (7 : Int) * (-225555696391943694465298592289 : Int) * (97881028688416188347438858240000000000000 : Int) = (-526296624914535287085696715341 : Int) * 93750000000 * 3132192918029318027118043463680 := by decide +kernel
  have hBridge813 : ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)))) = N3.frac (-526296624914535287085696715341) (97881028688416188347438858240000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge799).trans (N3.mul hInt809 hInt810 hInt811 hInt812)
  have hInt814 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt815 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt816 : (3915241147536647533897554329600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt817 : (7 : Int) * (-9022227855324733677411009520659 : Int) * (3915241147536647533897554329600000000000000 : Int) = (-21051864995757711913959022214871 : Int) * 93750000000 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge818 : ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)))) = N3.frac (-21051864995757711913959022214871) (3915241147536647533897554329600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge794 hBridge804).trans (N3.mul hInt814 hInt815 hInt816 hInt817)
  have hInt819 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt820 : (97881028688416188347438858240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt821 : (97881028688416188347438858240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt822 : ((0 : Int) * 97881028688416188347438858240000000000000 + (-526296624914535287085696715341 : Int) * 1) * (97881028688416188347438858240000000000000 : Int) = (-526296624914535287085696715341 : Int) * 1 * 97881028688416188347438858240000000000000 := by decide +kernel
  have hBridge823 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) = N3.frac (-526296624914535287085696715341) (97881028688416188347438858240000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge813).trans (N3.add hInt819 hInt820 hInt821 hInt822)
  have hInt824 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt825 : (3915241147536647533897554329600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt826 : (3915241147536647533897554329600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt827 : ((0 : Int) * 3915241147536647533897554329600000000000000 + (-21051864995757711913959022214871 : Int) * 1) * (3915241147536647533897554329600000000000000 : Int) = (-21051864995757711913959022214871 : Int) * 1 * 3915241147536647533897554329600000000000000 := by decide +kernel
  have hBridge828 : ((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) = N3.frac (-21051864995757711913959022214871) (3915241147536647533897554329600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge818).trans (N3.add hInt824 hInt825 hInt826 hInt827)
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
  have hInt846 : (6772309011955282220795769651200 : Int) ≠ 0 := by decide +kernel
  have hInt847 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt848 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt849 : ((-2603283567822857626160411738847 : Int) * 62643858360586360542360869273600 - (-19930374510672988579787061512139 : Int) * 6772309011955282220795769651200) * (250575433442345442169443477094400 : Int) = (-16599993966753777848786988288783 : Int) * 6772309011955282220795769651200 * 62643858360586360542360869273600 := by decide +kernel
  have hBridge850 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))) = N3.frac (-16599993966753777848786988288783) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge115 hBridge168).trans (N3.sub hInt846 hInt847 hInt848 hInt849)
  have hInt851 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt852 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt853 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt854 : ((-48160746004546359033367150083219 : Int) * 250575433442345442169443477094400 - (-79721498047526481940694690219457 : Int) * 125287716721172721084721738547200) * (250575433442345442169443477094400 : Int) = (-16599993961566236126039609946981 : Int) * 125287716721172721084721738547200 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge855 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))) = N3.frac (-16599993961566236126039609946981) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge120 hBridge163).trans (N3.sub hInt851 hInt852 hInt853 hInt854)
  have hInt856 : 0 < (1 : Int) := by decide +kernel
  have hInt857 : 0 < (1 : Int) := by decide +kernel
  have hInt858 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge859 : (0 : Rat) ≤ (q11RhoPQ 1) := by simpa only [hBridge1, hBridge845] using N3.le hInt856 hInt857 hInt858
  have hInt860 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt861 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt862 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt863 : (0 : Int) * (-16599993966753777848786988288783 : Int) * (1 : Int) = (0 : Int) * 1 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge864 : ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge850).trans (N3.mul hInt860 hInt861 hInt862 hInt863)
  have hInt865 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt866 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt867 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt868 : (0 : Int) * (-16599993961566236126039609946981 : Int) * (1 : Int) = (0 : Int) * 1 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge869 : ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge845 hBridge855).trans (N3.mul hInt865 hInt866 hInt867 hInt868)
  have hInt870 : (97881028688416188347438858240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt871 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt872 : (97881028688416188347438858240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt873 : ((-526296624914535287085696715341 : Int) * 1 + (0 : Int) * 97881028688416188347438858240000000000000) * (97881028688416188347438858240000000000000 : Int) = (-526296624914535287085696715341 : Int) * 97881028688416188347438858240000000000000 * 1 := by decide +kernel
  have hBridge874 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) = N3.frac (-526296624914535287085696715341) (97881028688416188347438858240000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge823 hBridge864).trans (N3.add hInt870 hInt871 hInt872 hInt873)
  have hInt875 : (3915241147536647533897554329600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt876 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt877 : (3915241147536647533897554329600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt878 : ((-21051864995757711913959022214871 : Int) * 1 + (0 : Int) * 3915241147536647533897554329600000000000000) * (3915241147536647533897554329600000000000000 : Int) = (-21051864995757711913959022214871 : Int) * 3915241147536647533897554329600000000000000 * 1 := by decide +kernel
  have hBridge879 : (((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) = N3.frac (-21051864995757711913959022214871) (3915241147536647533897554329600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge828 hBridge869).trans (N3.add hInt875 hInt876 hInt877 hInt878)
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
  have hInt897 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt898 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt899 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt900 : ((-79721498047526481940694690219457 : Int) * 100230173376938176867777390837760 - (-26073467784479319731898946925019 : Int) * 250575433442345442169443477094400) * (501150866884690884338886954188800 : Int) = (-29075657172656365221894645813819 : Int) * 250575433442345442169443477094400 * 100230173376938176867777390837760 := by decide +kernel
  have hBridge901 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))) = N3.frac (-29075657172656365221894645813819) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge163 hBridge216).trans (N3.sub hInt897 hInt898 hInt899 hInt900)
  have hInt902 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt903 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt904 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt905 : ((-19930374510672988579787061512139 : Int) * 501150866884690884338886954188800 - (-130367339080100165026258662966897 : Int) * 62643858360586360542360869273600) * (100230173376938176867777390837760 : Int) = (-5815131401056748722407565826043 : Int) * 62643858360586360542360869273600 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge906 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))) = N3.frac (-5815131401056748722407565826043) (100230173376938176867777390837760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge168 hBridge211).trans (N3.sub hInt902 hInt903 hInt904 hInt905)
  have hInt907 : 0 < (1 : Int) := by decide +kernel
  have hInt908 : 0 < (15000000000 : Int) := by decide +kernel
  have hInt909 : (0 : Int) * 15000000000 ≤ (4308106253 : Int) * 1 := by decide +kernel
  have hBridge910 : (0 : Rat) ≤ (q11RhoPQ 2) := by simpa only [hBridge1, hBridge896] using N3.le hInt907 hInt908 hInt909
  have hInt911 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt912 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt913 : (2505754334423454421694434770944000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt914 : (4308106253 : Int) * (-29075657172656365221894645813819 : Int) * (2505754334423454421694434770944000000000000 : Int) = (-41753673491868395877565352045911302570069 : Int) * 15000000000 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge915 : ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)))) = N3.frac (-41753673491868395877565352045911302570069) (2505754334423454421694434770944000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge901).trans (N3.mul hInt911 hInt912 hInt913 hInt914)
  have hInt916 : (15000000000 : Int) ≠ 0 := by decide +kernel
  have hInt917 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt918 : (501150866884690884338886954188800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt919 : (4308106253 : Int) * (-5815131401056748722407565826043 : Int) * (501150866884690884338886954188800000000000 : Int) = (-8350734650303076659617931849894986182293 : Int) * 15000000000 * 100230173376938176867777390837760 := by decide +kernel
  have hBridge920 : ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)))) = N3.frac (-8350734650303076659617931849894986182293) (501150866884690884338886954188800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge896 hBridge906).trans (N3.mul hInt916 hInt917 hInt918 hInt919)
  have hInt921 : (97881028688416188347438858240000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt922 : (2505754334423454421694434770944000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt923 : (12528771672117272108472173854720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt924 : ((-526296624914535287085696715341 : Int) * 2505754334423454421694434770944000000000000 + (-41753673491868395877565352045911302570069 : Int) * 97881028688416188347438858240000000000000) * (12528771672117272108472173854720000000000000 : Int) = (-208768367526707947376887276976525692413993 : Int) * 97881028688416188347438858240000000000000 * 2505754334423454421694434770944000000000000 := by decide +kernel
  have hBridge925 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) = N3.frac (-208768367526707947376887276976525692413993) (12528771672117272108472173854720000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge874 hBridge915).trans (N3.add hInt921 hInt922 hInt923 hInt924)
  have hInt926 : (3915241147536647533897554329600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt927 : (501150866884690884338886954188800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt928 : (1693077252988820555198942412800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt929 : ((-21051864995757711913959022214871 : Int) * 501150866884690884338886954188800000000000 + (-8350734650303076659617931849894986182293 : Int) * 3915241147536647533897554329600000000000000) * (1693077252988820555198942412800000000000000 : Int) = (-28211941395262551956334185725951827789853 : Int) * 3915241147536647533897554329600000000000000 * 501150866884690884338886954188800000000000 := by decide +kernel
  have hBridge930 : ((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) = N3.frac (-28211941395262551956334185725951827789853) (1693077252988820555198942412800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge879 hBridge920).trans (N3.add hInt926 hInt927 hInt928 hInt929)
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
  have hInt948 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt949 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt950 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt951 : ((-130367339080100165026258662966897 : Int) * 250575433442345442169443477094400 - (-53343432273867913107428159600403 : Int) * 501150866884690884338886954188800) * (501150866884690884338886954188800 : Int) = (-23680474532364338811402343766091 : Int) * 501150866884690884338886954188800 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge952 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))) = N3.frac (-23680474532364338811402343766091) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge211 hBridge264).trans (N3.sub hInt948 hInt949 hInt950 hInt951)
  have hInt953 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt954 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt955 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt956 : ((-26073467784479319731898946925019 : Int) * 31321929180293180271180434636800 - (-6667929091543407618719447971413 : Int) * 100230173376938176867777390837760) * (501150866884690884338886954188800 : Int) = (-23680473457702076759983567082487 : Int) * 100230173376938176867777390837760 * 31321929180293180271180434636800 := by decide +kernel
  have hBridge957 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))) = N3.frac (-23680473457702076759983567082487) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge216 hBridge259).trans (N3.sub hInt953 hInt954 hInt955 hInt956)
  have hInt958 : 0 < (1 : Int) := by decide +kernel
  have hInt959 : 0 < (375000000000 : Int) := by decide +kernel
  have hInt960 : (0 : Int) * 375000000000 ≤ (206939134529 : Int) * 1 := by decide +kernel
  have hBridge961 : (0 : Rat) ≤ (q11RhoPQ 3) := by simpa only [hBridge1, hBridge947] using N3.le hInt958 hInt959 hInt960
  have hInt962 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt963 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt964 : (62643858360586360542360869273600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt965 : (206939134529 : Int) * (-23680474532364338811402343766091 : Int) * (62643858360586360542360869273600000000000000 : Int) = (-1633472301654500757911641858585669985818713 : Int) * 375000000000 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge966 : ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)))) = N3.frac (-1633472301654500757911641858585669985818713) (62643858360586360542360869273600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge952).trans (N3.mul hInt962 hInt963 hInt964 hInt965)
  have hInt967 : (375000000000 : Int) ≠ 0 := by decide +kernel
  have hInt968 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt969 : (62643858360586360542360869273600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt970 : (206939134529 : Int) * (-23680473457702076759983567082487 : Int) * (62643858360586360542360869273600000000000000 : Int) = (-1633472227524607951278974610770691110964541 : Int) * 375000000000 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge971 : ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)))) = N3.frac (-1633472227524607951278974610770691110964541) (62643858360586360542360869273600000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge947 hBridge957).trans (N3.mul hInt967 hInt968 hInt969 hInt970)
  have hInt972 : (12528771672117272108472173854720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt973 : (62643858360586360542360869273600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt974 : (2409379167714860020860033433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt975 : ((-208768367526707947376887276976525692413993 : Int) * 62643858360586360542360869273600000000000000 + (-1633472301654500757911641858585669985818713 : Int) * 12528771672117272108472173854720000000000000) * (2409379167714860020860033433600000000000000 : Int) = (-102973620741847711338310701671857632611103 : Int) * 12528771672117272108472173854720000000000000 * 62643858360586360542360869273600000000000000 := by decide +kernel
  have hBridge976 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) = N3.frac (-102973620741847711338310701671857632611103) (2409379167714860020860033433600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge925 hBridge966).trans (N3.add hInt972 hInt973 hInt974 hInt975)
  have hInt977 : (1693077252988820555198942412800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt978 : (62643858360586360542360869273600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt979 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt980 : ((-28211941395262551956334185725951827789853 : Int) * 62643858360586360542360869273600000000000000 + (-1633472227524607951278974610770691110964541 : Int) * 1693077252988820555198942412800000000000000) * (31321929180293180271180434636800000000000000 : Int) = (-1338657029574661186831669741315454369594551 : Int) * 1693077252988820555198942412800000000000000 * 62643858360586360542360869273600000000000000 := by decide +kernel
  have hBridge981 : (((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) = N3.frac (-1338657029574661186831669741315454369594551) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge930 hBridge971).trans (N3.add hInt977 hInt978 hInt979 hInt980)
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
  have hInt999 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt1000 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt1001 : (15660964590146590135590217318400 : Int) ≠ 0 := by decide +kernel
  have hInt1002 : ((-6667929091543407618719447971413 : Int) * 31321929180293180271180434636800 - (-5596193310537856249186608352779 : Int) * 31321929180293180271180434636800) * (15660964590146590135590217318400 : Int) = (-535867890502775684766419809317 : Int) * 31321929180293180271180434636800 * 31321929180293180271180434636800 := by decide +kernel
  have hBridge1003 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))) = N3.frac (-535867890502775684766419809317) (15660964590146590135590217318400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge259 hBridge312).trans (N3.sub hInt999 hInt1000 hInt1001 hInt1002)
  have hInt1004 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1005 : (19275033341718880166880267468800 : Int) ≠ 0 := by decide +kernel
  have hInt1006 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt1007 : ((-53343432273867913107428159600403 : Int) * 19275033341718880166880267468800 - (-3443811268217256798363996230241 : Int) * 250575433442345442169443477094400) * (25057543344234544216944347709440 : Int) = (-857388578704357472869620860727 : Int) * 250575433442345442169443477094400 * 19275033341718880166880267468800 := by decide +kernel
  have hBridge1008 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))) = N3.frac (-857388578704357472869620860727) (25057543344234544216944347709440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge264 hBridge307).trans (N3.sub hInt1004 hInt1005 hInt1006 hInt1007)
  have hInt1009 : 0 < (1 : Int) := by decide +kernel
  have hInt1010 : 0 < (7500000000 : Int) := by decide +kernel
  have hInt1011 : (0 : Int) * 7500000000 ≤ (5217083837 : Int) * 1 := by decide +kernel
  have hBridge1012 : (0 : Rat) ≤ (q11RhoPQ 4) := by simpa only [hBridge1, hBridge998] using N3.le hInt1009 hInt1010 hInt1011
  have hInt1013 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1014 : (15660964590146590135590217318400 : Int) ≠ 0 := by decide +kernel
  have hInt1015 : (39152411475366475338975543296000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1016 : (5217083837 : Int) * (-535867890502775684766419809317 : Int) * (39152411475366475338975543296000000000000 : Int) = (-931889236769772276210498635848114236443 : Int) * 7500000000 * 15660964590146590135590217318400 := by decide +kernel
  have hBridge1017 : ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)))) = N3.frac (-931889236769772276210498635848114236443) (39152411475366475338975543296000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1003).trans (N3.mul hInt1013 hInt1014 hInt1015 hInt1016)
  have hInt1018 : (7500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1019 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt1020 : (62643858360586360542360869273600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1021 : (5217083837 : Int) * (-857388578704357472869620860727 : Int) * (62643858360586360542360869273600000000000 : Int) = (-1491022698662301924392755000272286589833 : Int) * 7500000000 * 25057543344234544216944347709440 := by decide +kernel
  have hBridge1022 : ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)))) = N3.frac (-1491022698662301924392755000272286589833) (62643858360586360542360869273600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge998 hBridge1008).trans (N3.mul hInt1018 hInt1019 hInt1020 hInt1021)
  have hInt1023 : (2409379167714860020860033433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1024 : (39152411475366475338975543296000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1025 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1026 : ((-102973620741847711338310701671857632611103 : Int) * 39152411475366475338975543296000000000000 + (-931889236769772276210498635848114236443 : Int) * 2409379167714860020860033433600000000000000) * (31321929180293180271180434636800000000000000 : Int) = (-2084168459059838068366438030412640613098739 : Int) * 2409379167714860020860033433600000000000000 * 39152411475366475338975543296000000000000 := by decide +kernel
  have hBridge1027 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) = N3.frac (-2084168459059838068366438030412640613098739) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge976 hBridge1017).trans (N3.add hInt1023 hInt1024 hInt1025 hInt1026)
  have hInt1028 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1029 : (62643858360586360542360869273600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1030 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1031 : ((-1338657029574661186831669741315454369594551 : Int) * 62643858360586360542360869273600000000000 + (-1491022698662301924392755000272286589833 : Int) * 31321929180293180271180434636800000000000000) * (31321929180293180271180434636800000000000000 : Int) = (-2084168378905812149028047241451597664511051 : Int) * 31321929180293180271180434636800000000000000 * 62643858360586360542360869273600000000000 := by decide +kernel
  have hBridge1032 : ((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) = N3.frac (-2084168378905812149028047241451597664511051) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge981 hBridge1022).trans (N3.add hInt1028 hInt1029 hInt1030 hInt1031)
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
  have hInt1050 : (19275033341718880166880267468800 : Int) ≠ 0 := by decide +kernel
  have hInt1051 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt1052 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1053 : ((-3443811268217256798363996230241 : Int) * 25057543344234544216944347709440 - (-3986780643699061551420509353491 : Int) * 19275033341718880166880267468800) * (250575433442345442169443477094400 : Int) = (-4901740049833722864526857458223 : Int) * 19275033341718880166880267468800 * 25057543344234544216944347709440 := by decide +kernel
  have hBridge1054 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))) = N3.frac (-4901740049833722864526857458223) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge307 hBridge360).trans (N3.sub hInt1050 hInt1051 hInt1052 hInt1053)
  have hInt1055 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt1056 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1057 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1058 : ((-5596193310537856249186608352779 : Int) * 250575433442345442169443477094400 - (-39867806438789279138098127705811 : Int) * 31321929180293180271180434636800) * (250575433442345442169443477094400 : Int) = (-4901740045513570855394739116421 : Int) * 31321929180293180271180434636800 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1059 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))) = N3.frac (-4901740045513570855394739116421) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge312 hBridge355).trans (N3.sub hInt1055 hInt1056 hInt1057 hInt1058)
  have hInt1060 : 0 < (1 : Int) := by decide +kernel
  have hInt1061 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1062 : (0 : Int) * 93750000000 ≤ (80414701531 : Int) * 1 := by decide +kernel
  have hBridge1063 : (0 : Rat) ≤ (q11RhoPQ 5) := by simpa only [hBridge1, hBridge1049] using N3.le hInt1060 hInt1061 hInt1062
  have hInt1064 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1065 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1066 : (7830482295073295067795108659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1067 : (80414701531 : Int) * (-4901740049833722864526857458223 : Int) * (7830482295073295067795108659200000000000000 : Int) = (-131390654363309296776499196678794615546471 : Int) * 93750000000 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1068 : ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)))) = N3.frac (-131390654363309296776499196678794615546471) (7830482295073295067795108659200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1054).trans (N3.mul hInt1064 hInt1065 hInt1066 hInt1067)
  have hInt1069 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1070 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1071 : (7830482295073295067795108659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1072 : (80414701531 : Int) * (-4901740045513570855394739116421 : Int) * (7830482295073295067795108659200000000000000 : Int) = (-131390654247508051982196102411535125313517 : Int) * 93750000000 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1073 : ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)))) = N3.frac (-131390654247508051982196102411535125313517) (7830482295073295067795108659200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1049 hBridge1059).trans (N3.mul hInt1069 hInt1070 hInt1071 hInt1072)
  have hInt1074 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1075 : (7830482295073295067795108659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1076 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1077 : ((-2084168459059838068366438030412640613098739 : Int) * 7830482295073295067795108659200000000000000 + (-131390654363309296776499196678794615546471 : Int) * 31321929180293180271180434636800000000000000) * (31321929180293180271180434636800000000000000 : Int) = (-2609731076513075255472434817127819075284623 : Int) * 31321929180293180271180434636800000000000000 * 7830482295073295067795108659200000000000000 := by decide +kernel
  have hBridge1078 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))))) = N3.frac (-2609731076513075255472434817127819075284623) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1027 hBridge1068).trans (N3.add hInt1074 hInt1075 hInt1076 hInt1077)
  have hInt1079 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1080 : (7830482295073295067795108659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1081 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1082 : ((-2084168378905812149028047241451597664511051 : Int) * 7830482295073295067795108659200000000000000 + (-131390654247508051982196102411535125313517 : Int) * 31321929180293180271180434636800000000000000) * (31321929180293180271180434636800000000000000 : Int) = (-2609730995895844356956831651097738165765119 : Int) * 31321929180293180271180434636800000000000000 * 7830482295073295067795108659200000000000000 := by decide +kernel
  have hBridge1083 : (((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))))) = N3.frac (-2609730995895844356956831651097738165765119) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1032 hBridge1073).trans (N3.add hInt1079 hInt1080 hInt1081 hInt1082)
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
  have hInt1101 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1102 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt1103 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1104 : ((-39867806438789279138098127705811 : Int) * 62643858360586360542360869273600 - (-9700829637447491431446166873911 : Int) * 250575433442345442169443477094400) * (250575433442345442169443477094400 : Int) = (-1064487888999313412313460210167 : Int) * 250575433442345442169443477094400 * 62643858360586360542360869273600 := by decide +kernel
  have hBridge1105 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo))) = N3.frac (-1064487888999313412313460210167) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge355 hBridge408).trans (N3.sub hInt1101 hInt1102 hInt1103 hInt1104)
  have hInt1106 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt1107 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt1108 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt1109 : ((-3986780643699061551420509353491 : Int) * 50115086688469088433888695418880 - (-7760663710722507736289328333309 : Int) * 25057543344234544216944347709440) * (50115086688469088433888695418880 : Int) = (-212897576675615366551690373673 : Int) * 25057543344234544216944347709440 * 50115086688469088433888695418880 := by decide +kernel
  have hBridge1110 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi))) = N3.frac (-212897576675615366551690373673) (50115086688469088433888695418880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge360 hBridge403).trans (N3.sub hInt1106 hInt1107 hInt1108 hInt1109)
  have hInt1111 : 0 < (1 : Int) := by decide +kernel
  have hInt1112 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1113 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1114 : (0 : Rat) ≤ (q11RhoPQ 6) := by simpa only [hBridge1, hBridge1100] using N3.le hInt1111 hInt1112 hInt1113
  have hInt1115 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1116 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1117 : (7830482295073295067795108659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1118 : (93749999999 : Int) * (-1064487888999313412313460210167 : Int) * (7830482295073295067795108659200000000000000 : Int) = (-33265246530873714838462527096947596596611 : Int) * 93750000000 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1119 : ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)))) = N3.frac (-33265246530873714838462527096947596596611) (7830482295073295067795108659200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1105).trans (N3.mul hInt1115 hInt1116 hInt1117 hInt1118)
  have hInt1120 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1121 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt1122 : (1566096459014659013559021731840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1123 : (93749999999 : Int) * (-212897576675615366551690373673 : Int) * (1566096459014659013559021731840000000000000 : Int) = (-6653049271042014345848452388430686542109 : Int) * 93750000000 * 50115086688469088433888695418880 := by decide +kernel
  have hBridge1124 : ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)))) = N3.frac (-6653049271042014345848452388430686542109) (1566096459014659013559021731840000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1100 hBridge1110).trans (N3.mul hInt1120 hInt1121 hInt1122 hInt1123)
  have hInt1125 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1126 : (7830482295073295067795108659200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1127 : (2409379167714860020860033433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1128 : ((-2609731076513075255472434817127819075284623 : Int) * 7830482295073295067795108659200000000000000 + (-33265246530873714838462527096947596596611 : Int) * 31321929180293180271180434636800000000000000) * (2409379167714860020860033433600000000000000 : Int) = (-210984004818197701140483455808893035513159 : Int) * 31321929180293180271180434636800000000000000 * 7830482295073295067795108659200000000000000 := by decide +kernel
  have hBridge1129 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo))))) = N3.frac (-210984004818197701140483455808893035513159) (2409379167714860020860033433600000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1078 hBridge1119).trans (N3.add hInt1125 hInt1126 hInt1127 hInt1128)
  have hInt1130 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1131 : (1566096459014659013559021731840000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1132 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1133 : ((-2609730995895844356956831651097738165765119 : Int) * 1566096459014659013559021731840000000000000 + (-6653049271042014345848452388430686542109 : Int) * 31321929180293180271180434636800000000000000) * (31321929180293180271180434636800000000000000 : Int) = (-2742791981316684643873800698866351896607299 : Int) * 31321929180293180271180434636800000000000000 * 1566096459014659013559021731840000000000000 := by decide +kernel
  have hBridge1134 : ((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi))))) = N3.frac (-2742791981316684643873800698866351896607299) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1083 hBridge1124).trans (N3.add hInt1130 hInt1131 hInt1132 hInt1133)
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
  have hInt1152 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt1153 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1154 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt1155 : ((-7760663710722507736289328333309 : Int) * 250575433442345442169443477094400 - (-41471503209028214496691870960377 : Int) * 50115086688469088433888695418880) * (31321929180293180271180434636800 : Int) = (333523081926959476905653661729 : Int) * 50115086688469088433888695418880 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1156 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))) = N3.frac (333523081926959476905653661729) (31321929180293180271180434636800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge403 hBridge456).trans (N3.sub hInt1152 hInt1153 hInt1154 hInt1155)
  have hInt1157 : (62643858360586360542360869273600 : Int) ≠ 0 := by decide +kernel
  have hInt1158 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt1159 : (9637516670859440083440133734400 : Int) ≠ 0 := by decide +kernel
  have hInt1160 : ((-9700829637447491431446166873911 : Int) * 125287716721172721084721738547200 - (-20735751720125728685910587565639 : Int) * 62643858360586360542360869273600) * (9637516670859440083440133734400 : Int) = (102622495786980447924481062909 : Int) * 62643858360586360542360869273600 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge1161 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))) = N3.frac (102622495786980447924481062909) (9637516670859440083440133734400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge408 hBridge451).trans (N3.sub hInt1157 hInt1158 hInt1159 hInt1160)
  have hInt1162 : 0 < (1 : Int) := by decide +kernel
  have hInt1163 : 0 < (93750000000 : Int) := by decide +kernel
  have hInt1164 : (0 : Int) * 93750000000 ≤ (93749999999 : Int) * 1 := by decide +kernel
  have hBridge1165 : (0 : Rat) ≤ (q11RhoPQ 7) := by simpa only [hBridge1, hBridge1151] using N3.le hInt1162 hInt1163 hInt1164
  have hInt1166 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1167 : (31321929180293180271180434636800 : Int) ≠ 0 := by decide +kernel
  have hInt1168 : (978810286884161883474388582400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1169 : (93749999999 : Int) * (333523081926959476905653661729 : Int) * (978810286884161883474388582400000000000000 : Int) = (10422596310106309292659357103396032112757 : Int) * 93750000000 * 31321929180293180271180434636800 := by decide +kernel
  have hBridge1170 : ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo)))) = N3.frac (10422596310106309292659357103396032112757) (978810286884161883474388582400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1156).trans (N3.mul hInt1166 hInt1167 hInt1168 hInt1169)
  have hInt1171 : (93750000000 : Int) ≠ 0 := by decide +kernel
  have hInt1172 : (9637516670859440083440133734400 : Int) ≠ 0 := by decide +kernel
  have hInt1173 : (301172395964357502607504179200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1174 : (93749999999 : Int) * (102622495786980447924481062909 : Int) * (301172395964357502607504179200000000000000 : Int) = (3206952993308931499044373066598089645697 : Int) * 93750000000 * 9637516670859440083440133734400 := by decide +kernel
  have hBridge1175 : ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi)))) = N3.frac (3206952993308931499044373066598089645697) (301172395964357502607504179200000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1151 hBridge1161).trans (N3.mul hInt1171 hInt1172 hInt1173 hInt1174)
  have hInt1176 : (2409379167714860020860033433600000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1177 : (978810286884161883474388582400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1178 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1179 : ((-210984004818197701140483455808893035513159 : Int) * 978810286884161883474388582400000000000000 + (10422596310106309292659357103396032112757 : Int) * 2409379167714860020860033433600000000000000) * (31321929180293180271180434636800000000000000 : Int) = (-2409268980713168217461185498206936434062843 : Int) * 2409379167714860020860033433600000000000000 * 978810286884161883474388582400000000000000 := by decide +kernel
  have hBridge1180 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))))) = N3.frac (-2409268980713168217461185498206936434062843) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1129 hBridge1170).trans (N3.add hInt1176 hInt1177 hInt1178 hInt1179)
  have hInt1181 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1182 : (301172395964357502607504179200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1183 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1184 : ((-2742791981316684643873800698866351896607299 : Int) * 301172395964357502607504179200000000000000 + (3206952993308931499044373066598089645697 : Int) * 31321929180293180271180434636800000000000000) * (31321929180293180271180434636800000000000000 : Int) = (-2409268870012555767973185899940150573454811 : Int) * 31321929180293180271180434636800000000000000 * 301172395964357502607504179200000000000000 := by decide +kernel
  have hBridge1185 : (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))))) = N3.frac (-2409268870012555767973185899940150573454811) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1134 hBridge1175).trans (N3.add hInt1181 hInt1182 hInt1183 hInt1184)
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
  have hInt1203 : (20046034675387635373555478167552 : Int) ≠ 0 := by decide +kernel
  have hInt1204 : (15660964590146590135590217318400 : Int) ≠ 0 := by decide +kernel
  have hInt1205 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1206 : ((-28654035903603118672193428492797 : Int) * 15660964590146590135590217318400 - (-14327422976413614095996568576747 : Int) * 20046034675387635373555478167552) * (501150866884690884338886954188800 : Int) = (-257873362344842315732945517864021 : Int) * 20046034675387635373555478167552 * 15660964590146590135590217318400 := by decide +kernel
  have hBridge1207 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo))) = N3.frac (-257873362344842315732945517864021) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge547 hBridge504).trans (N3.sub hInt1203 hInt1204 hInt1205 hInt1206)
  have hInt1208 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1209 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1210 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1211 : ((-716350897589371938602433843978123 : Int) * 250575433442345442169443477094400 - (-229238767622970839637146031398853 : Int) * 501150866884690884338886954188800) * (501150866884690884338886954188800 : Int) = (-257873362343430259328141781180417 : Int) * 501150866884690884338886954188800 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1212 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi))) = N3.frac (-257873362343430259328141781180417) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge552 hBridge499).trans (N3.sub hInt1208 hInt1209 hInt1210 hInt1211)
  have hInt1213 : 0 < (1 : Int) := by decide +kernel
  have hInt1214 : 0 < (187500000000 : Int) := by decide +kernel
  have hInt1215 : (0 : Int) * 187500000000 ≤ (145909140791 : Int) * 1 := by decide +kernel
  have hBridge1216 : (0 : Rat) ≤ (q11RhoFQ 0) := by simpa only [hBridge1, hBridge1202] using N3.le hInt1213 hInt1214 hInt1215
  have hInt1217 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1218 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1219 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1220 : (145909140791 : Int) * (-257873362344842315732945517864021 : Int) * (31321929180293180271180434636800000000000000 : Int) = (-12542026910874051779657607307717948560793537 : Int) * 187500000000 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1221 : ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)))) = N3.frac (-12542026910874051779657607307717948560793537) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1207).trans (N3.mul hInt1217 hInt1218 hInt1219 hInt1220)
  have hInt1222 : (187500000000 : Int) ≠ 0 := by decide +kernel
  have hInt1223 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1224 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1225 : (145909140791 : Int) * (-257873362343430259328141781180417 : Int) * (31321929180293180271180434636800000000000000 : Int) = (-12542026910805374467399826739554326075029949 : Int) * 187500000000 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1226 : ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)))) = N3.frac (-12542026910805374467399826739554326075029949) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1202 hBridge1212).trans (N3.mul hInt1222 hInt1223 hInt1224 hInt1225)
  have hInt1227 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1228 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1229 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1230 : ((0 : Int) * 31321929180293180271180434636800000000000000 + (-12542026910874051779657607307717948560793537 : Int) * 1) * (31321929180293180271180434636800000000000000 : Int) = (-12542026910874051779657607307717948560793537 : Int) * 1 * 31321929180293180271180434636800000000000000 := by decide +kernel
  have hBridge1231 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo))))) = N3.frac (-12542026910874051779657607307717948560793537) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1221).trans (N3.add hInt1227 hInt1228 hInt1229 hInt1230)
  have hInt1232 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1233 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1234 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1235 : ((0 : Int) * 31321929180293180271180434636800000000000000 + (-12542026910805374467399826739554326075029949 : Int) * 1) * (31321929180293180271180434636800000000000000 : Int) = (-12542026910805374467399826739554326075029949 : Int) * 1 * 31321929180293180271180434636800000000000000 := by decide +kernel
  have hBridge1236 : ((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi))))) = N3.frac (-12542026910805374467399826739554326075029949) (31321929180293180271180434636800000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge1226).trans (N3.add hInt1232 hInt1233 hInt1234 hInt1235)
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
  have hInt1254 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1255 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1256 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1257 : ((-911808155348206108253608420769697 : Int) * 501150866884690884338886954188800 - (-716350897589371938602433843978123 : Int) * 501150866884690884338886954188800) * (250575433442345442169443477094400 : Int) = (-97728628879417084825587288395787 : Int) * 501150866884690884338886954188800 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1258 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo))) = N3.frac (-97728628879417084825587288395787) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge595 hBridge552).trans (N3.sub hInt1254 hInt1255 hInt1256 hInt1257)
  have hInt1259 : (7710013336687552066752106987520 : Int) ≠ 0 := by decide +kernel
  have hInt1260 : (20046034675387635373555478167552 : Int) ≠ 0 := by decide +kernel
  have hInt1261 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt1262 : ((-14027817774576924308480100806583 : Int) * 20046034675387635373555478167552 - (-28654035903603118672193428492797 : Int) * 7710013336687552066752106987520) * (50115086688469088433888695418880 : Int) = (-19545725775742211324637084010797 : Int) * 7710013336687552066752106987520 * 20046034675387635373555478167552 := by decide +kernel
  have hBridge1263 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi))) = N3.frac (-19545725775742211324637084010797) (50115086688469088433888695418880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge600 hBridge547).trans (N3.sub hInt1259 hInt1260 hInt1261 hInt1262)
  have hInt1264 : 0 < (1 : Int) := by decide +kernel
  have hInt1265 : 0 < (300000000000 : Int) := by decide +kernel
  have hInt1266 : (0 : Int) * 300000000000 ≤ (65207867581 : Int) * 1 := by decide +kernel
  have hBridge1267 : (0 : Rat) ≤ (q11RhoFQ 1) := by simpa only [hBridge1, hBridge1253] using N3.le hInt1264 hInt1265 hInt1266
  have hInt1268 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1269 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1270 : (25057543344234544216944347709440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1271 : (65207867581 : Int) * (-97728628879417084825587288395787 : Int) * (25057543344234544216944347709440000000000000 : Int) = (-2124225163613907227925313460756445538093749 : Int) * 300000000000 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1272 : ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)))) = N3.frac (-2124225163613907227925313460756445538093749) (25057543344234544216944347709440000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1258).trans (N3.mul hInt1268 hInt1269 hInt1270 hInt1271)
  have hInt1273 : (300000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1274 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt1275 : (5011508668846908843388869541888000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1276 : (65207867581 : Int) * (-19545725775742211324637084010797 : Int) * (5011508668846908843388869541888000000000000 : Int) = (-424845032719712206016351192352674383424019 : Int) * 300000000000 * 50115086688469088433888695418880 := by decide +kernel
  have hBridge1277 : ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)))) = N3.frac (-424845032719712206016351192352674383424019) (5011508668846908843388869541888000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1253 hBridge1263).trans (N3.mul hInt1273 hInt1274 hInt1275 hInt1276)
  have hInt1278 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1279 : (25057543344234544216944347709440000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1280 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1281 : ((-12542026910874051779657607307717948560793537 : Int) * 25057543344234544216944347709440000000000000 + (-2124225163613907227925313460756445538093749 : Int) * 31321929180293180271180434636800000000000000) * (125287716721172721084721738547200000000000000 : Int) = (-60789233461565743258256996534654021933642893 : Int) * 31321929180293180271180434636800000000000000 * 25057543344234544216944347709440000000000000 := by decide +kernel
  have hBridge1282 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo))))) = N3.frac (-60789233461565743258256996534654021933642893) (125287716721172721084721738547200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1231 hBridge1272).trans (N3.add hInt1278 hInt1279 hInt1280 hInt1281)
  have hInt1283 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1284 : (5011508668846908843388869541888000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1285 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1286 : ((-12542026910805374467399826739554326075029949 : Int) * 5011508668846908843388869541888000000000000 + (-424845032719712206016351192352674383424019 : Int) * 31321929180293180271180434636800000000000000) * (125287716721172721084721738547200000000000000 : Int) = (-60789233461214303020008086767034163885720271 : Int) * 31321929180293180271180434636800000000000000 * 5011508668846908843388869541888000000000000 := by decide +kernel
  have hBridge1287 : (((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi))))) = N3.frac (-60789233461214303020008086767034163885720271) (125287716721172721084721738547200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1236 hBridge1277).trans (N3.add hInt1283 hInt1284 hInt1285 hInt1286)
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
  have hInt1305 : (38550066683437760333760534937600 : Int) ≠ 0 := by decide +kernel
  have hInt1306 : (7710013336687552066752106987520 : Int) ≠ 0 := by decide +kernel
  have hInt1307 : (2409379167714860020860033433600 : Int) ≠ 0 := by decide +kernel
  have hInt1308 : ((-81925015993559278701737766260643 : Int) * 7710013336687552066752106987520 - (-14027817774576924308480100806583 : Int) * 38550066683437760333760534937600) * (2409379167714860020860033433600 : Int) = (-736620445042166072458578889233 : Int) * 38550066683437760333760534937600 * 7710013336687552066752106987520 := by decide +kernel
  have hBridge1309 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo))) = N3.frac (-736620445042166072458578889233) (2409379167714860020860033433600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge643 hBridge600).trans (N3.sub hInt1305 hInt1306 hInt1307 hInt1308)
  have hInt1310 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1311 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1312 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt1313 : ((-1065025207903710268834113873046557 : Int) * 501150866884690884338886954188800 - (-911808155348206108253608420769697 : Int) * 501150866884690884338886954188800) * (25057543344234544216944347709440 : Int) = (-7660852627775208029025272613843 : Int) * 501150866884690884338886954188800 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1314 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi))) = N3.frac (-7660852627775208029025272613843) (25057543344234544216944347709440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge648 hBridge595).trans (N3.sub hInt1310 hInt1311 hInt1312 hInt1313)
  have hInt1315 : 0 < (1 : Int) := by decide +kernel
  have hInt1316 : 0 < (500000000000 : Int) := by decide +kernel
  have hInt1317 : (0 : Int) * 500000000000 ≤ (2229178589 : Int) * 1 := by decide +kernel
  have hBridge1318 : (0 : Rat) ≤ (q11RhoFQ 2) := by simpa only [hBridge1, hBridge1304] using N3.le hInt1315 hInt1316 hInt1317
  have hInt1319 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1320 : (2409379167714860020860033433600 : Int) ≠ 0 := by decide +kernel
  have hInt1321 : (1204689583857430010430016716800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1322 : (2229178589 : Int) * (-736620445042166072458578889233 : Int) * (1204689583857430010430016716800000000000000 : Int) = (-1642058524307647810906886649245606232237 : Int) * 500000000000 * 2409379167714860020860033433600 := by decide +kernel
  have hBridge1323 : ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)))) = N3.frac (-1642058524307647810906886649245606232237) (1204689583857430010430016716800000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1309).trans (N3.mul hInt1319 hInt1320 hInt1321 hInt1322)
  have hInt1324 : (500000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1325 : (25057543344234544216944347709440 : Int) ≠ 0 := by decide +kernel
  have hInt1326 : (12528771672117272108472173854720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1327 : (2229178589 : Int) * (-7660852627775208029025272613843 : Int) * (12528771672117272108472173854720000000000000 : Int) = (-17077408651320880443324028250666880607527 : Int) * 500000000000 * 25057543344234544216944347709440 := by decide +kernel
  have hBridge1328 : ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)))) = N3.frac (-17077408651320880443324028250666880607527) (12528771672117272108472173854720000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1304 hBridge1314).trans (N3.mul hInt1324 hInt1325 hInt1326 hInt1327)
  have hInt1329 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1330 : (1204689583857430010430016716800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1331 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1332 : ((-60789233461565743258256996534654021933642893 : Int) * 1204689583857430010430016716800000000000000 + (-1642058524307647810906886649245606232237 : Int) * 125287716721172721084721738547200000000000000) * (125287716721172721084721738547200000000000000 : Int) = (-60960007548093738630591312746175564981795541 : Int) * 125287716721172721084721738547200000000000000 * 1204689583857430010430016716800000000000000 := by decide +kernel
  have hBridge1333 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo))))) = N3.frac (-60960007548093738630591312746175564981795541) (125287716721172721084721738547200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1282 hBridge1323).trans (N3.add hInt1329 hInt1330 hInt1331 hInt1332)
  have hInt1334 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1335 : (12528771672117272108472173854720000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1336 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1337 : ((-60789233461214303020008086767034163885720271 : Int) * 12528771672117272108472173854720000000000000 + (-17077408651320880443324028250666880607527 : Int) * 125287716721172721084721738547200000000000000) * (125287716721172721084721738547200000000000000 : Int) = (-60960007547727511824441327049540832691795541 : Int) * 125287716721172721084721738547200000000000000 * 12528771672117272108472173854720000000000000 := by decide +kernel
  have hBridge1338 : ((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi))))) = N3.frac (-60960007547727511824441327049540832691795541) (125287716721172721084721738547200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1287 hBridge1328).trans (N3.add hInt1334 hInt1335 hInt1336 hInt1337)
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
  have hInt1356 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1357 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1358 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt1359 : ((-1189971750119478728852341423764747 : Int) * 501150866884690884338886954188800 - (-1065025207903710268834113873046557 : Int) * 501150866884690884338886954188800) * (50115086688469088433888695418880 : Int) = (-12494654221576846001822755071819 : Int) * 501150866884690884338886954188800 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1360 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo))) = N3.frac (-12494654221576846001822755071819) (50115086688469088433888695418880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge691 hBridge648).trans (N3.sub hInt1356 hInt1357 hInt1358 hInt1359)
  have hInt1361 : (100230173376938176867777390837760 : Int) ≠ 0 := by decide +kernel
  have hInt1362 : (38550066683437760333760534937600 : Int) ≠ 0 := by decide +kernel
  have hInt1363 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1364 : ((-237994350023754540129987911084589 : Int) * 38550066683437760333760534937600 - (-81925015993559278701737766260643 : Int) * 100230173376938176867777390837760) * (250575433442345442169443477094400 : Int) = (-62473271101251038763674297017293 : Int) * 100230173376938176867777390837760 * 38550066683437760333760534937600 := by decide +kernel
  have hBridge1365 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi))) = N3.frac (-62473271101251038763674297017293) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge696 hBridge643).trans (N3.sub hInt1361 hInt1362 hInt1363 hInt1364)
  have hInt1366 : 0 < (1 : Int) := by decide +kernel
  have hInt1367 : 0 < (1 : Int) := by decide +kernel
  have hInt1368 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge1369 : (0 : Rat) ≤ (q11RhoFQ 3) := by simpa only [hBridge1, hBridge1355] using N3.le hInt1366 hInt1367 hInt1368
  have hInt1370 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1371 : (50115086688469088433888695418880 : Int) ≠ 0 := by decide +kernel
  have hInt1372 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1373 : (0 : Int) * (-12494654221576846001822755071819 : Int) * (1 : Int) = (0 : Int) * 1 * 50115086688469088433888695418880 := by decide +kernel
  have hBridge1374 : ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1360).trans (N3.mul hInt1370 hInt1371 hInt1372 hInt1373)
  have hInt1375 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1376 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1377 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1378 : (0 : Int) * (-62473271101251038763674297017293 : Int) * (1 : Int) = (0 : Int) * 1 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1379 : ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1355 hBridge1365).trans (N3.mul hInt1375 hInt1376 hInt1377 hInt1378)
  have hInt1380 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1381 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1382 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1383 : ((-60960007548093738630591312746175564981795541 : Int) * 1 + (0 : Int) * 125287716721172721084721738547200000000000000) * (125287716721172721084721738547200000000000000 : Int) = (-60960007548093738630591312746175564981795541 : Int) * 125287716721172721084721738547200000000000000 * 1 := by decide +kernel
  have hBridge1384 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo))))) = N3.frac (-60960007548093738630591312746175564981795541) (125287716721172721084721738547200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1333 hBridge1374).trans (N3.add hInt1380 hInt1381 hInt1382 hInt1383)
  have hInt1385 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1386 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1387 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1388 : ((-60960007547727511824441327049540832691795541 : Int) * 1 + (0 : Int) * 125287716721172721084721738547200000000000000) * (125287716721172721084721738547200000000000000 : Int) = (-60960007547727511824441327049540832691795541 : Int) * 125287716721172721084721738547200000000000000 * 1 := by decide +kernel
  have hBridge1389 : (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi))))) = N3.frac (-60960007547727511824441327049540832691795541) (125287716721172721084721738547200000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1338 hBridge1379).trans (N3.add hInt1385 hInt1386 hInt1387 hInt1388)
  have hInt1390 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt1391 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1392 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1393 : ((-57182973860224106811979093774779 : Int) * 250575433442345442169443477094400 - (-41471503209028214496691870960377 : Int) * 125287716721172721084721738547200) * (250575433442345442169443477094400 : Int) = (-72894444511419999127266316589181 : Int) * 125287716721172721084721738547200 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1394 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))) = N3.frac (-72894444511419999127266316589181) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge67 hBridge456).trans (N3.sub hInt1390 hInt1391 hInt1392 hInt1393)
  have hInt1395 : (19275033341718880166880267468800 : Int) ≠ 0 := by decide +kernel
  have hInt1396 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt1397 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1398 : ((-8797380593853476886365942567589 : Int) * 125287716721172721084721738547200 - (-20735751720125728685910587565639 : Int) * 19275033341718880166880267468800) * (250575433442345442169443477094400 : Int) = (-72894444279843742150936078247379 : Int) * 19275033341718880166880267468800 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge1399 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))) = N3.frac (-72894444279843742150936078247379) (250575433442345442169443477094400) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge72 hBridge451).trans (N3.sub hInt1395 hInt1396 hInt1397 hInt1398)
  have hInt1400 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt1401 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1402 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1403 : ((-76354810909529184013662492676887 : Int) * 501150866884690884338886954188800 - (-219811050594565906090952551645761 : Int) * 125287716721172721084721738547200) * (501150866884690884338886954188800 : Int) = (-85608193043550829963697419061787 : Int) * 125287716721172721084721738547200 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1404 : (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo))) = N3.frac (-85608193043550829963697419061787) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge727 hBridge768).trans (N3.sub hInt1400 hInt1401 hInt1402 hInt1403)
  have hInt1405 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1406 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1407 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1408 : ((-152709621818705353926124051182873 : Int) * 501150866884690884338886954188800 - (-219811050595271934293354419987563 : Int) * 250575433442345442169443477094400) * (501150866884690884338886954188800 : Int) = (-85608193042138773558893682378183 : Int) * 250575433442345442169443477094400 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1409 : (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi))) = N3.frac (-85608193042138773558893682378183) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge732 hBridge763).trans (N3.sub hInt1405 hInt1406 hInt1407 hInt1408)
  have hInt1410 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1411 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1412 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1413 : ((-72894444511419999127266316589181 : Int) * 501150866884690884338886954188800 + (-85608193043550829963697419061787 : Int) * 250575433442345442169443477094400) * (501150866884690884338886954188800 : Int) = (-231397082066390828218230052240149 : Int) * 250575433442345442169443477094400 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1414 : ((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo)))) = N3.frac (-231397082066390828218230052240149) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1394 hBridge1404).trans (N3.add hInt1410 hInt1411 hInt1412 hInt1413)
  have hInt1415 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1416 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1417 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1418 : ((-72894444279843742150936078247379 : Int) * 501150866884690884338886954188800 + (-85608193042138773558893682378183 : Int) * 250575433442345442169443477094400) * (501150866884690884338886954188800 : Int) = (-231397081601826257860765838872941 : Int) * 250575433442345442169443477094400 * 501150866884690884338886954188800 := by decide +kernel
  have hBridge1419 : ((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi)))) = N3.frac (-231397081601826257860765838872941) (501150866884690884338886954188800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1399 hBridge1409).trans (N3.add hInt1415 hInt1416 hInt1417 hInt1418)
  have hInt1420 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt1421 : (65536000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1422 : (746772984988526827601920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1423 : (-2891299045384200000 : Int) * (157148464642155793327314923 : Int) * (746772984988526827601920000000000000000 : Int) = (-2271816029017288760519996325402514642083 : Int) * 2278970291102681969 * 65536000000000000000000000 := by decide +kernel
  have hBridge1424 : (q11EdgeS005G010082Xp * q11EdgeGlobals082L11.hi) = N3.frac (-2271816029017288760519996325402514642083) (746772984988526827601920000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge8).trans (N3.mul hInt1420 hInt1421 hInt1422 hInt1423)
  have hInt1425 : (2278970291102681969 : Int) ≠ 0 := by decide +kernel
  have hInt1426 : (524288000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1427 : (5974183879908214620815360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1428 : (-2891299045384200000 : Int) * (1257187716482548928405104471 : Int) * (5974183879908214620815360000000000000000 : Int) = (-18174528222673679982680236142103856663791 : Int) * 2278970291102681969 * 524288000000000000000000000 := by decide +kernel
  have hBridge1429 : (q11EdgeS005G010082Xp * q11EdgeGlobals082L11.lo) = N3.frac (-18174528222673679982680236142103856663791) (5974183879908214620815360000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge7).trans (N3.mul hInt1425 hInt1426 hInt1427 hInt1428)
  have hInt1430 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1431 : (250575433442345442169443477094400 : Int) ≠ 0 := by decide +kernel
  have hInt1432 : (12528771672117272108472173854720 : Int) ≠ 0 := by decide +kernel
  have hInt1433 : ((-229238767622970839637146031398853 : Int) * 250575433442345442169443477094400 - (-152709621818705353926124051182873 : Int) * 250575433442345442169443477094400) * (12528771672117272108472173854720 : Int) = (-3826457290213274285551099010799 : Int) * 250575433442345442169443477094400 * 250575433442345442169443477094400 := by decide +kernel
  have hBridge1434 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo))) = N3.frac (-3826457290213274285551099010799) (12528771672117272108472173854720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge499 hBridge732).trans (N3.sub hInt1430 hInt1431 hInt1432 hInt1433)
  have hInt1435 : (15660964590146590135590217318400 : Int) ≠ 0 := by decide +kernel
  have hInt1436 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt1437 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt1438 : ((-14327422976413614095996568576747 : Int) * 125287716721172721084721738547200 - (-76354810909529184013662492676887 : Int) * 15660964590146590135590217318400) * (125287716721172721084721738547200 : Int) = (-38264572901779728754310055937089 : Int) * 15660964590146590135590217318400 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge1439 : (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi))) = N3.frac (-38264572901779728754310055937089) (125287716721172721084721738547200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge504 hBridge727).trans (N3.sub hInt1435 hInt1436 hInt1437 hInt1438)
  have hInt1440 : (746772984988526827601920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1441 : (12528771672117272108472173854720 : Int) ≠ 0 := by decide +kernel
  have hInt1442 : (382347768314125735732183040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1443 : ((-2271816029017288760519996325402514642083 : Int) * 12528771672117272108472173854720 + (-3826457290213274285551099010799 : Int) * 746772984988526827601920000000000000000) * (382347768314125735732183040000000000000000 : Int) = (-1279944016152911241307597341347756197918371 : Int) * 746772984988526827601920000000000000000 * 12528771672117272108472173854720 := by decide +kernel
  have hBridge1444 : ((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)))) = N3.frac (-1279944016152911241307597341347756197918371) (382347768314125735732183040000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1424 hBridge1434).trans (N3.add hInt1440 hInt1441 hInt1442 hInt1443)
  have hInt1445 : (5974183879908214620815360000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1446 : (125287716721172721084721738547200 : Int) ≠ 0 := by decide +kernel
  have hInt1447 : (764695536628251471464366080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1448 : ((-18174528222673679982680236142103856663791 : Int) * 125287716721172721084721738547200 + (-38264572901779728754310055937089 : Int) * 5974183879908214620815360000000000000000) * (764695536628251471464366080000000000000000 : Int) = (-2559888031092195202543263438695940381480873 : Int) * 5974183879908214620815360000000000000000 * 125287716721172721084721738547200 := by decide +kernel
  have hBridge1449 : ((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)))) = N3.frac (-2559888031092195202543263438695940381480873) (764695536628251471464366080000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1429 hBridge1439).trans (N3.add hInt1445 hInt1446 hInt1447 hInt1448)
  have hInt1450 : (382347768314125735732183040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1451 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1452 : (382347768314125735732183040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1453 : ((-1279944016152911241307597341347756197918371 : Int) * 1 + (0 : Int) * 382347768314125735732183040000000000000000) * (382347768314125735732183040000000000000000 : Int) = (-1279944016152911241307597341347756197918371 : Int) * 382347768314125735732183040000000000000000 * 1 := by decide +kernel
  have hBridge1454 : (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)))) + (0 : Rat)) = N3.frac (-1279944016152911241307597341347756197918371) (382347768314125735732183040000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1444 hBridge1).trans (N3.add hInt1450 hInt1451 hInt1452 hInt1453)
  have hInt1455 : (764695536628251471464366080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1456 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1457 : (764695536628251471464366080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1458 : ((-2559888031092195202543263438695940381480873 : Int) * 1 + (0 : Int) * 764695536628251471464366080000000000000000) * (764695536628251471464366080000000000000000 : Int) = (-2559888031092195202543263438695940381480873 : Int) * 764695536628251471464366080000000000000000 * 1 := by decide +kernel
  have hBridge1459 : (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)))) + (0 : Rat)) = N3.frac (-2559888031092195202543263438695940381480873) (764695536628251471464366080000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1449 hBridge1).trans (N3.add hInt1455 hInt1456 hInt1457 hInt1458)
  have hInt1460 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1461 : (764695536628251471464366080000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1462 : (3058782146513005885857464320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1463 : ((-231397082066390828218230052240149 : Int) * 764695536628251471464366080000000000000000 - (-2559888031092195202543263438695940381480873 : Int) * 501150866884690884338886954188800) * (3058782146513005885857464320000000000000000 : Int) = (8827216418397157102786395721091445852095367 : Int) * 501150866884690884338886954188800 * 764695536628251471464366080000000000000000 := by decide +kernel
  have hBridge1464 : (((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)))) + (0 : Rat))) = N3.frac (8827216418397157102786395721091445852095367) (3058782146513005885857464320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1414 hBridge1459).trans (N3.sub hInt1460 hInt1461 hInt1462 hInt1463)
  have hInt1465 : (501150866884690884338886954188800 : Int) ≠ 0 := by decide +kernel
  have hInt1466 : (382347768314125735732183040000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1467 : (3058782146513005885857464320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1468 : ((-231397081601826257860765838872941 : Int) * 382347768314125735732183040000000000000000 - (-1279944016152911241307597341347756197918371 : Int) * 501150866884690884338886954188800) * (3058782146513005885857464320000000000000000 : Int) = (8827216426087143337072315358754821800143843 : Int) * 501150866884690884338886954188800 * 382347768314125735732183040000000000000000 := by decide +kernel
  have hBridge1469 : (((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)))) + (0 : Rat))) = N3.frac (8827216426087143337072315358754821800143843) (3058782146513005885857464320000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1419 hBridge1454).trans (N3.sub hInt1465 hInt1466 hInt1467 hInt1468)
  have hInt1470 : 0 < (1 : Int) := by decide +kernel
  have hInt1471 : 0 < (1 : Int) := by decide +kernel
  have hInt1472 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
  have hBridge1473 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge1, hBridge3] using N3.le hInt1470 hInt1471 hInt1472
  have hInt1474 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1475 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1476 : (15660964590146590135590217318400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1477 : (2 : Int) * (-2409268980713168217461185498206936434062843 : Int) * (15660964590146590135590217318400000000000000 : Int) = (-2409268980713168217461185498206936434062843 : Int) * 1 * 31321929180293180271180434636800000000000000 := by decide +kernel
  have hBridge1478 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo)))))) = N3.frac (-2409268980713168217461185498206936434062843) (15660964590146590135590217318400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1180).trans (N3.mul hInt1474 hInt1475 hInt1476 hInt1477)
  have hInt1479 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1480 : (31321929180293180271180434636800000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1481 : (15660964590146590135590217318400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1482 : (2 : Int) * (-2409268870012555767973185899940150573454811 : Int) * (15660964590146590135590217318400000000000000 : Int) = (-2409268870012555767973185899940150573454811 : Int) * 1 * 31321929180293180271180434636800000000000000 := by decide +kernel
  have hBridge1483 : ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi)))))) = N3.frac (-2409268870012555767973185899940150573454811) (15660964590146590135590217318400000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1185).trans (N3.mul hInt1479 hInt1480 hInt1481 hInt1482)
  have hInt1484 : (3058782146513005885857464320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1485 : (15660964590146590135590217318400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1486 : (391524114753664753389755432960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1487 : ((8827216418397157102786395721091445852095367 : Int) * 15660964590146590135590217318400000000000000 - (-2409268870012555767973185899940150573454811 : Int) * 3058782146513005885857464320000000000000000) * (391524114753664753389755432960000000000000000 : Int) = (1190115423305150003355988299798208833404577251 : Int) * 3058782146513005885857464320000000000000000 * 15660964590146590135590217318400000000000000 := by decide +kernel
  have hBridge1488 : ((((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))))))) = N3.frac (1190115423305150003355988299798208833404577251) (391524114753664753389755432960000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1464 hBridge1483).trans (N3.sub hInt1484 hInt1485 hInt1486 hInt1487)
  have hInt1489 : (3058782146513005885857464320000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1490 : (15660964590146590135590217318400000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1491 : (30117239596435750260750417920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1492 : ((8827216426087143337072315358754821800143843 : Int) * 15660964590146590135590217318400000000000000 - (-2409268980713168217461185498206936434062843 : Int) * 3058782146513005885857464320000000000000000) * (30117239596435750260750417920000000000000000 : Int) = (91547340542844888660137384875060815482306383 : Int) * 3058782146513005885857464320000000000000000 * 15660964590146590135590217318400000000000000 := by decide +kernel
  have hBridge1493 : ((((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))))))) = N3.frac (91547340542844888660137384875060815482306383) (30117239596435750260750417920000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1469 hBridge1478).trans (N3.sub hInt1489 hInt1490 hInt1491 hInt1492)
  have hInt1494 : (391524114753664753389755432960000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1495 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1496 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1497 : ((1190115423305150003355988299798208833404577251 : Int) * 125287716721172721084721738547200000000000000 - (-60960007547727511824441327049540832691795541 : Int) * 391524114753664753389755432960000000000000000) * (3132192918029318027118043463680000000000000000 : Int) = (11044923575134387822458939574624191484531506533 : Int) * 391524114753664753389755432960000000000000000 * 125287716721172721084721738547200000000000000 := by decide +kernel
  have hBridge1498 : (((((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)))))) = N3.frac (11044923575134387822458939574624191484531506533) (3132192918029318027118043463680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1488 hBridge1389).trans (N3.sub hInt1494 hInt1495 hInt1496 hInt1497)
  have hInt1499 : (30117239596435750260750417920000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1500 : (125287716721172721084721738547200000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1501 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1502 : ((91547340542844888660137384875060815482306383 : Int) * 125287716721172721084721738547200000000000000 - (-60960007548093738630591312746175564981795541 : Int) * 30117239596435750260750417920000000000000000) * (3132192918029318027118043463680000000000000000 : Int) = (11044923605158211886419070845660713934704752357 : Int) * 30117239596435750260750417920000000000000000 * 125287716721172721084721738547200000000000000 := by decide +kernel
  have hBridge1503 : (((((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)))))) = N3.frac (11044923605158211886419070845660713934704752357) (3132192918029318027118043463680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1493 hBridge1384).trans (N3.sub hInt1499 hInt1500 hInt1501 hInt1502)
  have hInt1504 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1505 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt1506 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1507 : (2 : Int) * (261596758297 : Int) * (549755813888 : Int) = (261596758297 : Int) * 1 * 1099511627776 := by decide +kernel
  have hBridge1508 : ((2 : Rat) * q11LiteralS005G010082FS48.d.lo) = N3.frac (261596758297) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge15).trans (N3.mul hInt1504 hInt1505 hInt1506 hInt1507)
  have hInt1509 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt1510 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt1511 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1512 : (2 : Int) * (65399189787 : Int) * (137438953472 : Int) = (65399189787 : Int) * 1 * 274877906944 := by decide +kernel
  have hBridge1513 : ((2 : Rat) * q11LiteralS005G010082FS48.d.hi) = N3.frac (65399189787) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge16).trans (N3.mul hInt1509 hInt1510 hInt1511 hInt1512)
  have hInt1514 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1515 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt1516 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1517 : ((11044923575134387822458939574624191484531506533 : Int) * 137438953472 - (65399189787 : Int) * 3132192918029318027118043463680000000000000000) * (3132192918029318027118043463680000000000000000 : Int) = (9554495469266798466505601068594191484531506533 : Int) * 3132192918029318027118043463680000000000000000 * 137438953472 := by decide +kernel
  have hBridge1518 : ((((((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G010082FS48.d.hi)) = N3.frac (9554495469266798466505601068594191484531506533) (3132192918029318027118043463680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1498 hBridge1513).trans (N3.sub hInt1514 hInt1515 hInt1516 hInt1517)
  have hInt1519 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1520 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt1521 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1522 : ((11044923605158211886419070845660713934704752357 : Int) * 549755813888 - (261596758297 : Int) * 3132192918029318027118043463680000000000000000) * (3132192918029318027118043463680000000000000000 : Int) = (9554495504139131824786688228678213934704752357 : Int) * 3132192918029318027118043463680000000000000000 * 549755813888 := by decide +kernel
  have hBridge1523 : ((((((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G010082FS48.d.lo)) = N3.frac (9554495504139131824786688228678213934704752357) (3132192918029318027118043463680000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1503 hBridge1508).trans (N3.sub hInt1519 hInt1520 hInt1521 hInt1522)
  have hBridge1524 : q11EdgeS005G010082D.lo = N3.frac (9554495469266798466505601068594191484531506533) (3132192918029318027118043463680000000000000000) := by simp only [q11EdgeS005G010082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge1525 : q11EdgeS005G010082D.hi = N3.frac (9554495504139131824786688228678213934704752357) (3132192918029318027118043463680000000000000000) := by simp only [q11EdgeS005G010082D, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt1526 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1527 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1528 : (9554495469266798466505601068594191484531506533 : Int) * 3132192918029318027118043463680000000000000000 = (9554495469266798466505601068594191484531506533 : Int) * 3132192918029318027118043463680000000000000000 := by decide +kernel
  have hBridge1529 : ((((((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.lo)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.lo) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.hi)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi))))) + ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)))))) - ((2 : Rat) * q11LiteralS005G010082FS48.d.hi)) = q11EdgeS005G010082D.lo := by simpa only [hBridge1518, hBridge1524] using N3.eq hInt1526 hInt1527 hInt1528
  have hInt1530 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1531 : (3132192918029318027118043463680000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt1532 : (9554495504139131824786688228678213934704752357 : Int) * 3132192918029318027118043463680000000000000000 = (9554495504139131824786688228678213934704752357 : Int) * 3132192918029318027118043463680000000000000000 := by decide +kernel
  have hBridge1533 : ((((((((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.lo)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.hi))) + (((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E2.l.hi) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E2.a.hi)))) - (((q11EdgeS005G010082Xp * q11EdgeGlobals082L11.hi) + (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * q11EdgeS005G010082E0.l.lo) + (q11EdgeS005G010082Yp * q11EdgeS005G010082E0.a.lo)))) + (0 : Rat))) - ((2 : Rat) * (((((((((0 : Rat) + ((q11RhoPQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 0 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 0 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.lo))))) + ((q11RhoPQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.lo))))) + ((q11RhoPQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.lo))))) + ((q11RhoPQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.lo))))) + ((q11RhoPQ 4) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.lo))))) + ((q11RhoPQ 5) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 5 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 5 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.lo))))) + ((q11RhoPQ 6) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 6 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 6 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.lo))))) + ((q11RhoPQ 7) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 7 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 7 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082PE.getD 8 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082PE.getD 8 dflt).a.lo))))))) - (((((0 : Rat) + ((q11RhoFQ 0) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 0 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 0 dflt).a.lo))))) + ((q11RhoFQ 1) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 1 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 1 dflt).a.lo))))) + ((q11RhoFQ 2) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 2 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 2 dflt).a.lo))))) + ((q11RhoFQ 3) * (((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 4 dflt).l.hi) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 4 dflt).a.hi)) - ((q11EdgeS005G010082Xp * (q11EdgeS005G010082FE.getD 3 dflt).l.lo) + (q11EdgeS005G010082Yp * (q11EdgeS005G010082FE.getD 3 dflt).a.lo)))))) - ((2 : Rat) * q11LiteralS005G010082FS48.d.lo)) = q11EdgeS005G010082D.hi := by simpa only [hBridge1523, hBridge1525] using N3.eq hInt1530 hInt1531 hInt1532
  simp only [q11QIFields082, q11DICoreLiteral082, q11SegCombI, sumIdx, add, sub, smul, pt, if_neg (not_le_of_gt hBridge38), if_neg (not_le_of_gt hBridge52), if_pos hBridge808, if_pos hBridge859, if_pos hBridge910, if_pos hBridge961, if_pos hBridge1012, if_pos hBridge1063, if_pos hBridge1114, if_pos hBridge1165, if_pos hBridge1216, if_pos hBridge1267, if_pos hBridge1318, if_pos hBridge1369, if_pos hBridge1473]
  exact ⟨hBridge1529, hBridge1533⟩
theorem q11EdgeS005G010082W_exact : q11WIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G010082C q11LiteralS005G010082S = q11EdgeS005G010082W := by
  exact q11WIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G010082C q11LiteralS005G010082S q11EdgeS005G010082X q11EdgeS005G010082Y q11EdgeS005G010082PE q11EdgeS005G010082FE q11EdgeS005G010082E0 q11EdgeS005G010082E2 q11LiteralS005G010082FS48 q11EdgeS005G010082W
    q11EdgeS005G010082X_exact q11EdgeS005G010082Y_exact q11EdgeS005G010082PE_exact q11EdgeS005G010082FE_exact q11EdgeS005G010082E0_exact q11EdgeS005G010082E2_exact q11LiteralS005G010082FS48_exact q11EdgeS005G010082WCore_exact
theorem q11EdgeS005G010082WDI_exact : q11WDIFrom (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G010082C q11LiteralS005G010082S = (q11EdgeS005G010082W, q11EdgeS005G010082D) := by
  exact q11WDIFromReceipts082_exact (fun k => q11BTab.getD k (pt 0)) q11LiteralS005G010082C q11LiteralS005G010082S q11EdgeS005G010082X q11EdgeS005G010082Y q11EdgeS005G010082Xp q11EdgeS005G010082Yp q11EdgeS005G010082PE q11EdgeS005G010082FE q11EdgeS005G010082E0 q11EdgeS005G010082E2 q11LiteralS005G010082FS48 q11EdgeS005G010082W q11EdgeS005G010082D
    q11EdgeS005G010082X_exact q11EdgeS005G010082Y_exact q11EdgeS005G010082Xp_exact q11EdgeS005G010082Yp_exact q11EdgeS005G010082PE_exact q11EdgeS005G010082FE_exact q11EdgeS005G010082E0_exact q11EdgeS005G010082E2_exact q11LiteralS005G010082FS48_exact q11EdgeS005G010082WCore_exact q11EdgeS005G010082DCore_exact
def q11EdgeS005G010082TAtanMagnitude : Rat := ((1130915687 : Rat) / 1000000000)
def q11EdgeS005G010082TAtanReduced : Rat := ((1000000000 : Rat) / 1130915687)
def q11EdgeS005G010082TAtanRatio : Rat := ((607252939 : Rat) / 7523662748)
def q11EdgeS005G010082TAtanDown : Rat := ((88744231339 : Rat) / 1099511627776)
def q11EdgeS005G010082TAtanUp : Rat := ((22186057835 : Rat) / 274877906944)
def q11EdgeS005G010082TAtanIndex : Nat := 3
theorem q11EdgeS005G010082TAtanMagnitude_exact : q11AtanMagnitude082 q11LiteralS005G010082T = q11EdgeS005G010082TAtanMagnitude := by
  have hBridge1 : q11LiteralS005G010082T = N3.frac (1130915687) (1000000000) := by simp only [q11LiteralS005G010082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1000000000 ≤ (1130915687 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11LiteralS005G010082T := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G010082TAtanMagnitude = N3.frac (1130915687) (1000000000) := by simp only [q11EdgeS005G010082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1130915687 : Int) * 1000000000 = (1130915687 : Int) * 1000000000 := by decide +kernel
  have hBridge11 : q11LiteralS005G010082T = q11EdgeS005G010082TAtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]
  exact hBridge11
theorem q11EdgeS005G010082TAtanReduced_exact : q11AtanPArg082 q11EdgeS005G010082TAtanMagnitude = q11EdgeS005G010082TAtanReduced := by
  have hBridge1 : q11EdgeS005G010082TAtanMagnitude = N3.frac (1130915687) (1000000000) := by simp only [q11EdgeS005G010082TAtanMagnitude, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G010082TAtanReduced = N3.frac (1000000000) (1130915687) := by simp only [q11EdgeS005G010082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt6 : (1 : Int) * 1000000000 < (1130915687 : Int) * 1 := by decide +kernel
  have hBridge7 : (1 : Rat) < q11EdgeS005G010082TAtanMagnitude := by simpa only [hBridge3, hBridge1] using N3.lt hInt4 hInt5 hInt6
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) * 1000000000 * (1130915687 : Int) = (1000000000 : Int) * 1 * (1130915687 : Int) := by decide +kernel
  have hBridge13 : ((1 : Rat) / q11EdgeS005G010082TAtanMagnitude) = N3.frac (1000000000) (1130915687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge3 hBridge1).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hBridge14 : (q11AtanPArg082 q11EdgeS005G010082TAtanMagnitude) = ((1 : Rat) / q11EdgeS005G010082TAtanMagnitude) := by rw [q11AtanPArg082, if_pos hBridge7]
  have hBridge15 : (q11AtanPArg082 q11EdgeS005G010082TAtanMagnitude) = N3.frac (1000000000) (1130915687) := hBridge14.trans hBridge13
  have hInt16 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1000000000 : Int) * 1130915687 = (1000000000 : Int) * 1130915687 := by decide +kernel
  have hBridge19 : (q11AtanPArg082 q11EdgeS005G010082TAtanMagnitude) = q11EdgeS005G010082TAtanReduced := by simpa only [hBridge15, hBridge2] using N3.eq hInt16 hInt17 hInt18
  exact hBridge19
theorem q11EdgeS005G010082TAtanIndex_exact : atIdx q11EdgeS005G010082TAtanReduced = q11EdgeS005G010082TAtanIndex := by
  have hBridge1 : q11EdgeS005G010082TAtanReduced = N3.frac (1000000000) (1130915687) := by simp only [q11EdgeS005G010082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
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
  have hInt27 : 0 < (1130915687 : Int) := by decide +kernel
  have hInt28 : (1 : Int) * 1130915687 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge29 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082TAtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt26 hInt27 hInt28
  have hInt30 : 0 < (8 : Int) := by decide +kernel
  have hInt31 : 0 < (1130915687 : Int) := by decide +kernel
  have hInt32 : (3 : Int) * 1130915687 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge33 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082TAtanReduced := by simpa only [hBridge17, hBridge1] using N3.le hInt30 hInt31 hInt32
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1130915687 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1130915687 ≤ (1000000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G010082TAtanReduced := by simpa only [hBridge25, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge29), if_neg (not_lt_of_ge hBridge33), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G010082TAtanIndex]
theorem q11EdgeS005G010082TAtanRatio_exact : (q11EdgeS005G010082TAtanReduced - (q11EdgeS005G010082TAtanIndex : Rat) / 4) / (1 + q11EdgeS005G010082TAtanReduced * ((q11EdgeS005G010082TAtanIndex : Rat) / 4)) = q11EdgeS005G010082TAtanRatio := by
  have hBridge1 : q11EdgeS005G010082TAtanReduced = N3.frac (1000000000) (1130915687) := by simp only [q11EdgeS005G010082TAtanReduced, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : q11EdgeS005G010082TAtanRatio = N3.frac (607252939) (7523662748) := by simp only [q11EdgeS005G010082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge3 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge4 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge5 : (q11EdgeS005G010082TAtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G010082TAtanIndex, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge6 : (q11EdgeS005G010082TAtanIndex : Rat) = N3.frac (3) (1) := hBridge5.trans hBridge4
  have hBridge7 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge13 : ((q11EdgeS005G010082TAtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge6 hBridge7).trans (N3.div hInt8 hInt11 hInt9 hInt10 hInt12)
  have hInt14 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4523662748 : Int) ≠ 0 := by decide +kernel
  have hInt17 : ((1000000000 : Int) * 4 - (3 : Int) * 1130915687) * (4523662748 : Int) = (607252939 : Int) * 1130915687 * 4 := by decide +kernel
  have hBridge18 : (q11EdgeS005G010082TAtanReduced - ((q11EdgeS005G010082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (607252939) (4523662748) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge13).trans (N3.sub hInt14 hInt15 hInt16 hInt17)
  have hInt19 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1000000000 : Int) * (3 : Int) * (1130915687 : Int) = (750000000 : Int) * 1130915687 * 4 := by decide +kernel
  have hBridge23 : (q11EdgeS005G010082TAtanReduced * ((q11EdgeS005G010082TAtanIndex : Rat) / (4 : Rat))) = N3.frac (750000000) (1130915687) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge13).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1130915687 + (750000000 : Int) * 1) * (1130915687 : Int) = (1880915687 : Int) * 1 * 1130915687 := by decide +kernel
  have hBridge28 : ((1 : Rat) + (q11EdgeS005G010082TAtanReduced * ((q11EdgeS005G010082TAtanIndex : Rat) / (4 : Rat)))) = N3.frac (1880915687) (1130915687) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge3 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4523662748 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1130915687 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (7523662748 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1880915687 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (607252939 : Int) * 1130915687 * (7523662748 : Int) = (607252939 : Int) * 4523662748 * (1880915687 : Int) := by decide +kernel
  have hBridge34 : ((q11EdgeS005G010082TAtanReduced - ((q11EdgeS005G010082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082TAtanReduced * ((q11EdgeS005G010082TAtanIndex : Rat) / (4 : Rat))))) = N3.frac (607252939) (7523662748) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge18 hBridge28).trans (N3.div hInt29 hInt32 hInt30 hInt31 hInt33)
  have hInt35 : (7523662748 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (7523662748 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (607252939 : Int) * 7523662748 = (607252939 : Int) * 7523662748 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G010082TAtanReduced - ((q11EdgeS005G010082TAtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G010082TAtanReduced * ((q11EdgeS005G010082TAtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G010082TAtanRatio := by simpa only [hBridge34, hBridge2] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G010082TAtanDown_exact : rdn q11EdgeS005G010082TAtanRatio = q11EdgeS005G010082TAtanDown := by
  have hBridge1 : q11EdgeS005G010082TAtanRatio = N3.frac (607252939) (7523662748) := by simp only [q11EdgeS005G010082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt2 : 0 < (7523662748 : Nat) := by decide +kernel
  have hInt3 : (88744231339 : Int) * 7523662748 ≤ (607252939 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (607252939 : Int) * 1099511627776 < ((88744231339 : Int)+1) * 7523662748 := by decide +kernel
  have hBridge5 : ⌊q11EdgeS005G010082TAtanRatio * (1099511627776 : Rat)⌋ = (88744231339 : Int) := N3.floor_mul (88744231339 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : (rdn q11EdgeS005G010082TAtanRatio) = N3.frac (88744231339) 1099511627776 := by rw [root129_rdn_floor, hBridge5]; rfl
  have hBridge7 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (88744231339 : Int) * 1099511627776 = (88744231339 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : (rdn q11EdgeS005G010082TAtanRatio) = q11EdgeS005G010082TAtanDown := by simpa only [hBridge6, hBridge7] using N3.eq hInt8 hInt9 hInt10
  exact hBridge11
theorem q11EdgeS005G010082TAtanUp_exact : rup q11EdgeS005G010082TAtanRatio = q11EdgeS005G010082TAtanUp := by
  have hBridge1 : q11EdgeS005G010082TAtanRatio = N3.frac (607252939) (7523662748) := by simp only [q11EdgeS005G010082TAtanRatio, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hBridge2 : (-q11EdgeS005G010082TAtanRatio) = N3.frac (-607252939) (7523662748) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (607252939) (7523662748))
  have hInt3 : 0 < (7523662748 : Nat) := by decide +kernel
  have hInt4 : (-88744231340 : Int) * 7523662748 ≤ (-607252939 : Int) * 1099511627776 := by decide +kernel
  have hInt5 : (-607252939 : Int) * 1099511627776 < ((-88744231340 : Int)+1) * 7523662748 := by decide +kernel
  have hBridge6 : ⌊(-q11EdgeS005G010082TAtanRatio) * (1099511627776 : Rat)⌋ = (-88744231340 : Int) := N3.floor_mul (-88744231340 : Int) hInt3 hBridge2 hInt4 hInt5
  have hBridge7 : (rup q11EdgeS005G010082TAtanRatio) = N3.frac (88744231340) 1099511627776 := by rw [rup, root129_rdn_floor, hBridge6]; simp only [N3.frac, neg_div, neg_neg, Int.cast_neg, Int.cast_ofNat, Nat.cast_zero, Int.cast_zero, Nat.cast_one, Int.cast_one, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G010082TAtanUp = N3.frac (22186057835) (274877906944) := by simp only [q11EdgeS005G010082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (88744231340 : Int) * 274877906944 = (22186057835 : Int) * 1099511627776 := by decide +kernel
  have hBridge12 : (rup q11EdgeS005G010082TAtanRatio) = q11EdgeS005G010082TAtanUp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
def q11EdgeS005G010082TAtanH0 : Rat := ((8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G010082TAtanH1 : Rat := ((2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G010082TAtanH2 : Rat := ((1218756224588824523695186694799396464850591101566034804302249042631902303693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G010082TAtanH3 : Rat := ((143959457084269306840853702103571057543160496918415 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G010082TAtanH4 : Rat := ((13227304168397371374171647 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G010082TAtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G010082TAtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G010082TAtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G010082TAtanP1 : Rat := ((7875538595949949732921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G010082TAtanP2 : Rat := ((62024108176297305595760959667066679231192241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G010082TAtanP3 : Rat := ((488473257821804279410661744085607025149228066875210841950357465961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G010082TAtanP4 : Rat := ((3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G010082TAtanP5 : Rat := ((30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G010082TAtanP6 : Rat := ((238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G010082TAtanH6_exact : hsum (-q11EdgeS005G010082TAtanDown ^ 2) 6 0 = q11EdgeS005G010082TAtanH6 := by
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : q11EdgeS005G010082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) = q11EdgeS005G010082TAtanH6 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact (q11HornerZero082_exact (-q11EdgeS005G010082TAtanDown ^ 2) 6).trans hBridge6
theorem q11EdgeS005G010082TAtanH5_exact : hsum (-q11EdgeS005G010082TAtanDown ^ 2) 5 1 = q11EdgeS005G010082TAtanH5 := by
  have hBridge1 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (-7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082TAtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G010082TAtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (-7875538595949949732921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge15 : ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (11 : Rat)) = N3.frac (1) (11) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge21 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge26 : ((1 / (11 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH6)) = q11EdgeS005G010082TAtanH5 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (5 : Nat) + 1 = 11 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G010082TAtanDown ^ 2) 5 0 q11EdgeS005G010082TAtanH6 q11EdgeS005G010082TAtanH5
    q11EdgeS005G010082TAtanH6_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_0b9ba13e87701393 : q11EdgeS005G010082TAtanH4 = N3.frac (13227304168397371374171647) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanH4_exact : hsum (-q11EdgeS005G010082TAtanDown ^ 2) 4 2 = q11EdgeS005G010082TAtanH4 := by
  have hBridge1 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (-7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082TAtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G010082TAtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (-7875538595949949732921 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7875538595949949732921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge15 : ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH5) = N3.frac (-7875538595949949732921) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (9 : Rat)) = N3.frac (1) (9) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7875538595949949732921 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13227304168397371374171647 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH5)) = N3.frac (13227304168397371374171647) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082TAtanH4 = N3.frac (13227304168397371374171647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b9ba13e87701393
  have hInt23 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt25 : (13227304168397371374171647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13227304168397371374171647 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (9 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH5)) = q11EdgeS005G010082TAtanH4 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (4 : Nat) + 1 = 9 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G010082TAtanDown ^ 2) 4 1 q11EdgeS005G010082TAtanH5 q11EdgeS005G010082TAtanH4
    q11EdgeS005G010082TAtanH5_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_708982f0bf24a5d8 : q11EdgeS005G010082TAtanH3 = N3.frac (143959457084269306840853702103571057543160496918415) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanH3_exact : hsum (-q11EdgeS005G010082TAtanDown ^ 2) 3 3 = q11EdgeS005G010082TAtanH3 := by
  have hBridge1 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (-7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082TAtanH4 = N3.frac (13227304168397371374171647) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0b9ba13e87701393
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (-7875538595949949732921 : Int) * (13227304168397371374171647 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-104172144498583151615870905048708771825260690887 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH4) = N3.frac (-104172144498583151615870905048708771825260690887) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (7 : Rat)) = N3.frac (1) (7) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-104172144498583151615870905048708771825260690887 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143959457084269306840853702103571057543160496918415 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH4)) = N3.frac (143959457084269306840853702103571057543160496918415) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082TAtanH3 = N3.frac (143959457084269306840853702103571057543160496918415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_708982f0bf24a5d8
  have hInt23 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt25 : (143959457084269306840853702103571057543160496918415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143959457084269306840853702103571057543160496918415 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (7 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH4)) = q11EdgeS005G010082TAtanH3 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (3 : Nat) + 1 = 7 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G010082TAtanDown ^ 2) 3 2 q11EdgeS005G010082TAtanH4 q11EdgeS005G010082TAtanH3
    q11EdgeS005G010082TAtanH4_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_3ef7812e620e078e : q11EdgeS005G010082TAtanH2 = N3.frac (1218756224588824523695186694799396464850591101566034804302249042631902303693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanH2_exact : hsum (-q11EdgeS005G010082TAtanDown ^ 2) 2 4 = q11EdgeS005G010082TAtanH2 := by
  have hBridge1 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (-7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082TAtanH3 = N3.frac (143959457084269306840853702103571057543160496918415) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_708982f0bf24a5d8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (-7875538595949949732921 : Int) * (143959457084269306840853702103571057543160496918415 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1133758260519163341207694643089213323571047793753826735204810972776640215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH3) = N3.frac (-1133758260519163341207694643089213323571047793753826735204810972776640215) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (5 : Rat)) = N3.frac (1) (5) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1133758260519163341207694643089213323571047793753826735204810972776640215 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218756224588824523695186694799396464850591101566034804302249042631902303693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH3)) = N3.frac (1218756224588824523695186694799396464850591101566034804302249042631902303693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082TAtanH2 = N3.frac (1218756224588824523695186694799396464850591101566034804302249042631902303693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ef7812e620e078e
  have hInt23 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (1218756224588824523695186694799396464850591101566034804302249042631902303693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218756224588824523695186694799396464850591101566034804302249042631902303693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (5 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH3)) = q11EdgeS005G010082TAtanH2 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (2 : Nat) + 1 = 5 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G010082TAtanDown ^ 2) 2 3 q11EdgeS005G010082TAtanH3 q11EdgeS005G010082TAtanH2
    q11EdgeS005G010082TAtanH3_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_f94bdaeb8c142d39 : q11EdgeS005G010082TAtanH1 = N3.frac (2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanH1_exact : hsum (-q11EdgeS005G010082TAtanDown ^ 2) 1 5 = q11EdgeS005G010082TAtanH1 := by
  have hBridge1 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (-7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082TAtanH2 = N3.frac (1218756224588824523695186694799396464850591101566034804302249042631902303693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3ef7812e620e078e
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-7875538595949949732921 : Int) * (1218756224588824523695186694799396464850591101566034804302249042631902303693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9598361685803532692087894979948710278375310540403682623497268327741258950811436067642329981977253 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH2) = N3.frac (-9598361685803532692087894979948710278375310540403682623497268327741258950811436067642329981977253) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (3 : Rat)) = N3.frac (1) (3) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9598361685803532692087894979948710278375310540403682623497268327741258950811436067642329981977253 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH2)) = N3.frac (2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082TAtanH1 = N3.frac (2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f94bdaeb8c142d39
  have hInt23 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (3 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH2)) = q11EdgeS005G010082TAtanH1 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (1 : Nat) + 1 = 3 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G010082TAtanDown ^ 2) 1 4 q11EdgeS005G010082TAtanH2 q11EdgeS005G010082TAtanH1
    q11EdgeS005G010082TAtanH2_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
private theorem root158SharedFracBridge_78159092f471a24d : q11EdgeS005G010082TAtanH0 = N3.frac (8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanH0_exact : hsum (-q11EdgeS005G010082TAtanDown ^ 2) 0 6 = q11EdgeS005G010082TAtanH0 := by
  have hBridge1 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (-7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G010082TAtanH1 = N3.frac (2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f94bdaeb8c142d39
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (-7875538595949949732921 : Int) * (2457466664802847612474162175645883982087748412781530266665335788706922524325828399208878880429768027 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-19353873566915224239835593375178421220592399080968141470991550292136547125773811853243752902915579743691597695946635116867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge15 : ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH1) = N3.frac (-19353873566915224239835593375178421220592399080968141470991550292136547125773811853243752902915579743691597695946635116867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : (1 / (1 : Rat)) = N3.frac (1) (1) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-19353873566915224239835593375178421220592399080968141470991550292136547125773811853243752902915579743691597695946635116867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge21 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH1)) = N3.frac (8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge15).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G010082TAtanH0 = N3.frac (8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78159092f471a24d
  have hInt23 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt25 : (8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge26 : ((1 / (1 : Rat)) + ((-(q11EdgeS005G010082TAtanDown ^ 2)) * q11EdgeS005G010082TAtanH1)) = q11EdgeS005G010082TAtanH0 := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  have hHornerDen : 2 * (0 : Nat) + 1 = 1 := rfl
  exact q11HornerNext082_exact (-q11EdgeS005G010082TAtanDown ^ 2) 0 5 q11EdgeS005G010082TAtanH1 q11EdgeS005G010082TAtanH0
    q11EdgeS005G010082TAtanH1_exact (by simpa only [hHornerDen, Nat.cast_ofNat, Nat.cast_one] using hBridge26)
theorem q11EdgeS005G010082TAtanP0_exact : (q11EdgeS005G010082TAtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G010082TAtanP0 := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : q11EdgeS005G010082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G010082TAtanP0 := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]
  exact hBridge6
private theorem root158SharedFracBridge_685a22c190efa3b9 : q11EdgeS005G010082TAtanP1 = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanP1_exact : (q11EdgeS005G010082TAtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G010082TAtanP1 := by
  have hBridge1 : q11EdgeS005G010082TAtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G010082TAtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge9 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (1 : Int) * (7875538595949949732921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G010082TAtanP0 * (q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G010082TAtanP1 = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_685a22c190efa3b9
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7875538595949949732921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7875538595949949732921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082TAtanP0 * (q11EdgeS005G010082TAtanDown ^ 2)) = q11EdgeS005G010082TAtanP1 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082TAtanDown ^ 2) 0 q11EdgeS005G010082TAtanP0 q11EdgeS005G010082TAtanP1 q11EdgeS005G010082TAtanP0_exact hBridge19
private theorem root158SharedFracBridge_a99b5c190c407308 : q11EdgeS005G010082TAtanP2 = N3.frac (62024108176297305595760959667066679231192241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanP2_exact : (q11EdgeS005G010082TAtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G010082TAtanP2 := by
  have hBridge1 : q11EdgeS005G010082TAtanP1 = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_685a22c190efa3b9
  have hBridge2 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge9 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (7875538595949949732921 : Int) * (7875538595949949732921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (62024108176297305595760959667066679231192241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G010082TAtanP1 * (q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (62024108176297305595760959667066679231192241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G010082TAtanP2 = N3.frac (62024108176297305595760959667066679231192241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a99b5c190c407308
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62024108176297305595760959667066679231192241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (62024108176297305595760959667066679231192241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082TAtanP1 * (q11EdgeS005G010082TAtanDown ^ 2)) = q11EdgeS005G010082TAtanP2 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082TAtanDown ^ 2) 1 q11EdgeS005G010082TAtanP1 q11EdgeS005G010082TAtanP2 q11EdgeS005G010082TAtanP1_exact hBridge19
private theorem root158SharedFracBridge_6f01539c0eaef927 : q11EdgeS005G010082TAtanP3 = N3.frac (488473257821804279410661744085607025149228066875210841950357465961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanP3_exact : (q11EdgeS005G010082TAtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G010082TAtanP3 := by
  have hBridge1 : q11EdgeS005G010082TAtanP2 = N3.frac (62024108176297305595760959667066679231192241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a99b5c190c407308
  have hBridge2 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge9 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (62024108176297305595760959667066679231192241 : Int) * (7875538595949949732921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (488473257821804279410661744085607025149228066875210841950357465961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G010082TAtanP2 * (q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (488473257821804279410661744085607025149228066875210841950357465961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G010082TAtanP3 = N3.frac (488473257821804279410661744085607025149228066875210841950357465961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f01539c0eaef927
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488473257821804279410661744085607025149228066875210841950357465961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (488473257821804279410661744085607025149228066875210841950357465961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082TAtanP2 * (q11EdgeS005G010082TAtanDown ^ 2)) = q11EdgeS005G010082TAtanP3 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082TAtanDown ^ 2) 2 q11EdgeS005G010082TAtanP2 q11EdgeS005G010082TAtanP3 q11EdgeS005G010082TAtanP2_exact hBridge19
private theorem root158SharedFracBridge_a01cfc604fecfd84 : q11EdgeS005G010082TAtanP4 = N3.frac (3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanP4_exact : (q11EdgeS005G010082TAtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G010082TAtanP4 := by
  have hBridge1 : q11EdgeS005G010082TAtanP3 = N3.frac (488473257821804279410661744085607025149228066875210841950357465961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6f01539c0eaef927
  have hBridge2 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge9 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (488473257821804279410661744085607025149228066875210841950357465961 : Int) * (7875538595949949732921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G010082TAtanP3 * (q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G010082TAtanP4 = N3.frac (3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a01cfc604fecfd84
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082TAtanP3 * (q11EdgeS005G010082TAtanDown ^ 2)) = q11EdgeS005G010082TAtanP4 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082TAtanDown ^ 2) 3 q11EdgeS005G010082TAtanP3 q11EdgeS005G010082TAtanP4 q11EdgeS005G010082TAtanP3_exact hBridge19
private theorem root158SharedFracBridge_c9481f800a1dba88 : q11EdgeS005G010082TAtanP5 = N3.frac (30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanP5_exact : (q11EdgeS005G010082TAtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G010082TAtanP5 := by
  have hBridge1 : q11EdgeS005G010082TAtanP4 = N3.frac (3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a01cfc604fecfd84
  have hBridge2 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge9 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (3846989995065030275841704169472704093639875720033634566839908963568559882325130298602081 : Int) * (7875538595949949732921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G010082TAtanP4 * (q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G010082TAtanP5 = N3.frac (30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9481f800a1dba88
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082TAtanP4 * (q11EdgeS005G010082TAtanDown ^ 2)) = q11EdgeS005G010082TAtanP5 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082TAtanDown ^ 2) 4 q11EdgeS005G010082TAtanP4 q11EdgeS005G010082TAtanP5 q11EdgeS005G010082TAtanP4_exact hBridge19
private theorem root158SharedFracBridge_0846fc97f9469930 : q11EdgeS005G010082TAtanP6 = N3.frac (238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanP6_exact : (q11EdgeS005G010082TAtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G010082TAtanP6 := by
  have hBridge1 : q11EdgeS005G010082TAtanP5 = N3.frac (30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c9481f800a1dba88
  have hBridge2 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt6 : (88744231339 : Int) * (88744231339 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7875538595949949732921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge7 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (q11EdgeS005G010082TAtanDown ^ 2) = (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanDown) := pow_two q11EdgeS005G010082TAtanDown
  have hBridge9 : (q11EdgeS005G010082TAtanDown ^ 2) = N3.frac (7875538595949949732921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge8.trans hBridge7
  have hInt10 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (30297118184367952590596621915817307722739422639281167044275393954777127324726129384331916178459766825604808601 : Int) * (7875538595949949732921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge14 : (q11EdgeS005G010082TAtanP5 * (q11EdgeS005G010082TAtanDown ^ 2)) = N3.frac (238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : q11EdgeS005G010082TAtanP6 = N3.frac (238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0846fc97f9469930
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G010082TAtanP5 * (q11EdgeS005G010082TAtanDown ^ 2)) = q11EdgeS005G010082TAtanP6 := by simpa only [hBridge14, hBridge15] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G010082TAtanDown ^ 2) 5 q11EdgeS005G010082TAtanP5 q11EdgeS005G010082TAtanP6 q11EdgeS005G010082TAtanP5_exact hBridge19
def q11EdgeS005G010082TAtanSeries : QI := ⟨((12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101 : Rat) / (45045 * 2 ^ 520)), ((12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G010082TAtanShifted : QI := ⟨((10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G010082TAtanPositive : QI := ⟨((12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109 : Rat) / (4295825958251953125 * 2 ^ 520)), ((12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G010082TAtanValue : QI := ⟨((931019601371 : Rat) / 1099511627776), ((931019601373 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ba8a0c0ca5015d9d : q11EdgeS005G010082TAtanSeries.lo = N3.frac (12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_0a016793b707e938 : q11EdgeS005G010082TAtanSeries.hi = N3.frac (12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanSeries, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G010082TAtanSeries_exact : atser q11EdgeS005G010082TAtanRatio = q11EdgeS005G010082TAtanSeries := by
  exact q11Atser082_exact q11EdgeS005G010082TAtanRatio q11EdgeS005G010082TAtanDown q11EdgeS005G010082TAtanUp q11EdgeS005G010082TAtanH0 q11EdgeS005G010082TAtanP6 q11EdgeS005G010082TAtanSeries
    q11EdgeS005G010082TAtanDown_exact q11EdgeS005G010082TAtanUp_exact q11EdgeS005G010082TAtanH0_exact q11EdgeS005G010082TAtanP6_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G010082TAtanSeries.lo = N3.frac (12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba8a0c0ca5015d9d
      have hBridge3 : q11EdgeS005G010082TAtanSeries.hi = N3.frac (12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a016793b707e938
      have hBridge4 : q11EdgeS005G010082TAtanDown = N3.frac (88744231339) (1099511627776) := by simp only [q11EdgeS005G010082TAtanDown, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge5 : q11EdgeS005G010082TAtanUp = N3.frac (22186057835) (274877906944) := by simp only [q11EdgeS005G010082TAtanUp, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge6 : q11EdgeS005G010082TAtanH0 = N3.frac (8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78159092f471a24d
      have hBridge7 : q11EdgeS005G010082TAtanP6 = N3.frac (238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0846fc97f9469930
      have hInt8 : 0 < (1 : Int) := by decide +kernel
      have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
      have hInt10 : (0 : Int) * 1099511627776 ≤ (88744231339 : Int) * 1 := by decide +kernel
      have hBridge11 : (0 : Rat) ≤ q11EdgeS005G010082TAtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt15 : (88744231339 : Int) * (8928141954004223038917924337615257723331838173072291330487243120121207463162580927538477396212762006181712893189623429430973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (792321094993582266748685877651026770975467104695238542203564007040372600830913402401783833873327713940739677064498939215716809043862847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
      have hBridge16 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanH0) = N3.frac (792321094993582266748685877651026770975467104695238542203564007040372600830913402401783833873327713940739677064498939215716809043862847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
      have hInt17 : (2 : Int)*6+1 = 13 := by decide +kernel
      have hBridge18 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
      have hBridge19 : ((2 : Rat)*6+1) = (13 : Rat) := by exact_mod_cast hInt17
      have hBridge20 : ((2 : Rat)*6+1) = N3.frac (13) (1) := hBridge19.trans hBridge18
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt24 : (88744231339 : Int) * (238606123607046875635890238975270898984401348940321179368495824456811548338422319825472792001880995225495318823890679509813273653521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (21174917032285797062048606098833434959666213462783525246839107374050818060071731412872803558465155963438911044568915862464776277800981355894619 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
      have hBridge25 : (q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanP6) = N3.frac (21174917032285797062048606098833434959666213462783525246839107374050818060071731412872803558465155963438911044568915862464776277800981355894619) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt21 hInt22 hInt23 hInt24)
      have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
      have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt28 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt29 : (13 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (21174917032285797062048606098833434959666213462783525246839107374050818060071731412872803558465155963438911044568915862464776277800981355894619 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (21174917032285797062048606098833434959666213462783525246839107374050818060071731412872803558465155963438911044568915862464776277800981355894619 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
      have hBridge31 : ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanP6) / ((2 : Rat)*6+1)) = N3.frac (21174917032285797062048606098833434959666213462783525246839107374050818060071731412872803558465155963438911044568915862464776277800981355894619) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge25 hBridge20).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
      have hInt32 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt33 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt34 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt35 : ((792321094993582266748685877651026770975467104695238542203564007040372600830913402401783833873327713940739677064498939215716809043862847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (21174917032285797062048606098833434959666213462783525246839107374050818060071731412872803558465155963438911044568915862464776277800981355894619 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge36 : ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanH0) - ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge31).trans (N3.sub hInt32 hInt33 hInt34 hInt35)
      have hInt37 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
      have hInt38 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
      have hInt39 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt40 : ((792321094993582266748685877651026770975467104695238542203564007040372600830913402401783833873327713940739677064498939215716809043862847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (21174917032285797062048606098833434959666213462783525246839107374050818060071731412872803558465155963438911044568915862464776277800981355894619 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12452146579120073100873515805238582783027141794542575267833081195694106018000267300777884637416308557399797235618817359713602653905417760262570991335742656814771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanH0) + ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanP6) / ((2 : Rat)*6+1))) = N3.frac (12452146579120073100873515805238582783027141794542575267833081195694106018000267300777884637416308557399797235618817359713602653905417760262570991335742656814771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge31).trans (N3.add hInt37 hInt38 hInt39 hInt40)
      have hInt42 : (274877906944 : Int) ≠ 0 := by decide +kernel
      have hInt43 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt45 : ((22186057835 : Int) * 1099511627776 - (88744231339 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
      have hBridge46 : (q11EdgeS005G010082TAtanUp - q11EdgeS005G010082TAtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt42 hInt43 hInt44 hInt45)
      have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt48 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt49 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt50 : ((12452146579120073100873515805238582783027141794542575267833081195694106018000267300777884637416308557399797235618817359713602653905417760262570991335742656814771 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
      have hBridge51 : (((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanH0) + ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G010082TAtanUp - q11EdgeS005G010082TAtanDown)) = N3.frac (12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge41 hBridge46).trans (N3.add hInt47 hInt48 hInt49 hInt50)
      have hInt52 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt54 : (12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge55 : ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanH0) - ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanP6) / ((2 : Rat)*6+1))) = q11EdgeS005G010082TAtanSeries.lo := by simpa only [hBridge36, hBridge2] using N3.eq hInt52 hInt53 hInt54
      have hInt56 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt58 : (12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge59 : (((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanH0) + ((q11EdgeS005G010082TAtanDown * q11EdgeS005G010082TAtanP6) / ((2 : Rat)*6+1))) + (q11EdgeS005G010082TAtanUp - q11EdgeS005G010082TAtanDown)) = q11EdgeS005G010082TAtanSeries.hi := by simpa only [hBridge51, hBridge3] using N3.eq hInt56 hInt57 hInt58
      simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan]
      exact ⟨hBridge55, hBridge59⟩)
private theorem root158SharedFracBridge_765ed0ed4c2b657a : q11EdgeS005G010082TAtanShifted.lo = N3.frac (10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
private theorem root158SharedFracBridge_fe4e02f02d90a9f4 : q11EdgeS005G010082TAtanShifted.hi = N3.frac (10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanShifted, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one, root158_natMulPowRatCast, Nat.cast_ofNat, Nat.cast_one]
theorem q11EdgeS005G010082TAtanShifted_exact : atanS q11EdgeS005G010082TAtanReduced = q11EdgeS005G010082TAtanShifted := by
  exact q11AtanS082_exact q11EdgeS005G010082TAtanReduced q11EdgeS005G010082TAtanRatio q11EdgeS005G010082TAtanIndex q11EdgeS005G010082TAtanSeries q11EdgeS005G010082TAtanShifted
    q11EdgeS005G010082TAtanIndex_exact q11EdgeS005G010082TAtanRatio_exact q11EdgeS005G010082TAtanSeries_exact
    (by
      have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hBridge2 : q11EdgeS005G010082TAtanShifted.lo = N3.frac (10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_765ed0ed4c2b657a
      have hBridge3 : q11EdgeS005G010082TAtanShifted.hi = N3.frac (10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe4e02f02d90a9f4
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
      have hBridge22 : q11EdgeS005G010082TAtanSeries.lo = N3.frac (12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba8a0c0ca5015d9d
      have hBridge23 : q11EdgeS005G010082TAtanSeries.hi = N3.frac (12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a016793b707e938
      have hInt24 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt25 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt27 : ((321750554396642193401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12452146579119926358698482064664942786186876878838304780973784105864145422986165128608728340317617348871137072087990728060063791318490879362965830534946307105101 : Int) * 500000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109 : Int) * 500000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge28 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G010082TAtanSeries.lo) = N3.frac (10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge14 hBridge22).trans (N3.add hInt24 hInt25 hInt26 hInt27)
      have hInt29 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
      have hInt30 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
      have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt32 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12452146579260692264322499675301166830243174970785020871169424821184556743246592170753020979774627745812292231459711763825966415233743214327044532147364497792691 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge33 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G010082TAtanSeries.hi) = N3.frac (10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge21 hBridge23).trans (N3.add hInt29 hInt30 hInt31 hInt32)
      have hInt34 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt35 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt36 : (10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge37 : (((643501108793284386802 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G010082TAtanSeries.lo) = q11EdgeS005G010082TAtanShifted.lo := by simpa only [hBridge28, hBridge2] using N3.eq hInt34 hInt35 hInt36
      have hInt38 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt39 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
      have hInt40 : (10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
      have hBridge41 : (((643501108793284386803 : Rat) / ((10 : Rat)^21)) + q11EdgeS005G010082TAtanSeries.hi) = q11EdgeS005G010082TAtanShifted.hi := by simpa only [hBridge33, hBridge3] using N3.eq hInt38 hInt39 hInt40
      simp only [q11QIFields082, q11EdgeS005G010082TAtanIndex, atTab, add, pt]
      exact ⟨hBridge37, hBridge41⟩)
private theorem root158SharedFracBridge_f1fd67993d4f903a : q11EdgeS005G010082TAtanPositive.lo = N3.frac (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce3cdd74ed215423 : q11EdgeS005G010082TAtanPositive.hi = N3.frac (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G010082TAtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G010082TAtanPositive_exact : atanP q11EdgeS005G010082TAtanMagnitude = q11EdgeS005G010082TAtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G010082TAtanMagnitude q11EdgeS005G010082TAtanReduced q11EdgeS005G010082TAtanShifted q11EdgeS005G010082TAtanPositive q11EdgeS005G010082TAtanReduced_exact q11EdgeS005G010082TAtanShifted_exact ?_
  have hBridge1 : q11EdgeS005G010082TAtanMagnitude = N3.frac (1130915687) (1000000000) := by simp only [q11EdgeS005G010082TAtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082TAtanShifted.lo = N3.frac (10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_765ed0ed4c2b657a
  have hBridge3 : q11EdgeS005G010082TAtanShifted.hi = N3.frac (10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe4e02f02d90a9f4
  have hBridge4 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1000000000 < (1130915687 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G010082TAtanMagnitude := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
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
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10675945360488419875570541305758872993375432177068559164354383968735405320115872432813079455135611553029177862909816888525392284668476985565912853260375271320157566899304170051 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082TAtanShifted.hi) = N3.frac (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge3).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge15 hBridge24).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (10675945360474995392673867148050083577886046767456473176411536566938312032042951266831424426238794907847990661516830720047344076423336245878067643987309531803149863256250482109 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082TAtanShifted.lo) = N3.frac (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge2).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G010082TAtanPositive.lo = N3.frac (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1fd67993d4f903a
  have hBridge46 : q11EdgeS005G010082TAtanPositive.hi = N3.frac (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce3cdd74ed215423
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G010082TAtanShifted.hi) = q11EdgeS005G010082TAtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G010082TAtanShifted.lo) = q11EdgeS005G010082TAtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge20, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G010082TAtanValue_exact : atanI q11LiteralS005G010082T = q11EdgeS005G010082TAtanValue := by
  refine q11AtanI082_exact q11LiteralS005G010082T q11EdgeS005G010082TAtanMagnitude q11EdgeS005G010082TAtanPositive q11EdgeS005G010082TAtanValue q11EdgeS005G010082TAtanMagnitude_exact q11EdgeS005G010082TAtanPositive_exact ?_
  have hBridge1 : q11LiteralS005G010082T = N3.frac (1130915687) (1000000000) := by simp only [q11LiteralS005G010082T, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G010082TAtanPositive.lo = N3.frac (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f1fd67993d4f903a
  have hBridge3 : q11EdgeS005G010082TAtanPositive.hi = N3.frac (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce3cdd74ed215423
  have hBridge4 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1000000000 ≤ (1130915687 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11LiteralS005G010082T := by simpa only [hBridge4, hBridge1] using N3.le hInt5 hInt6 hInt7
  have hInt9 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt10 : (931019601371 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3190868493723065992784943992097152658801262814342003270349974058117107385193152725851544287905659789510113941283196250880315873589974437591789755497240145743018649228970819584 rfl
  have hInt11 : (12485427617972077054402427322106525463554000636863367393533398357937211834068829219795526492564275798457498963088036205884836930791255109841190918718239672823327352832841842109 : Int) * 1099511627776 < ((931019601371 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11554119499545105060689468997262767722358601282058982073877511909471927300711703806620145842976375486376055127369398088980703258520966315416928597029104046256981350771029180415 rfl
  have hBridge12 : (rdn q11EdgeS005G010082TAtanPositive.lo) = N3.frac (931019601371) 1099511627776 := root129_rdn_cert (931019601371 : Int) hInt9 hBridge2 hInt10 hInt11
  have hInt13 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : ((931019601373 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3206255623289598448454632235351254481536601176976477009980770820119124002421783498753909692210665851624007109510042849828995366204372392122848624969799649577612876039151681535 rfl
  have hInt15 : (12485427617985501537372826419781655734310758111422252983382045080216310048862887815615126694890616726301044615135432550742315984379658821228341223651860116105378648238527251011 : Int) * 1099511627776 ≤ (931019601373 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11538732369978572605019780754008665899623262919424508334246715147469910683483073033717780438671369424262161959142551490032023765906568360885869727556544542422387123960848318464 rfl
  have hBridge16 : (rup q11EdgeS005G010082TAtanPositive.hi) = N3.frac (931019601373) 1099511627776 := root129_rup_cert (931019601373 : Int) hInt13 hBridge3 hInt14 hInt15
  have hBridge17 : q11EdgeS005G010082TAtanValue.lo = N3.frac (931019601371) (1099511627776) := by simp only [q11EdgeS005G010082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge18 : q11EdgeS005G010082TAtanValue.hi = N3.frac (931019601373) (1099511627776) := by simp only [q11EdgeS005G010082TAtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (931019601371 : Int) * 1099511627776 = (931019601371 : Int) * 1099511627776 := by decide +kernel
  have hBridge22 : (rdn q11EdgeS005G010082TAtanPositive.lo) = q11EdgeS005G010082TAtanValue.lo := by simpa only [hBridge12, hBridge17] using N3.eq hInt19 hInt20 hInt21
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (931019601373 : Int) * 1099511627776 = (931019601373 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rup q11EdgeS005G010082TAtanPositive.hi) = q11EdgeS005G010082TAtanValue.hi := by simpa only [hBridge16, hBridge18] using N3.eq hInt23 hInt24 hInt25
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge22, hBridge26⟩
def q11EdgeS005G010082T : QI := ⟨((931019601371 : Rat) / 549755813888), ((931019601373 : Rat) / 549755813888)⟩
theorem q11EdgeS005G010082T_exact : smul 2 (atanI q11LiteralS005G010082T) = q11EdgeS005G010082T := by
  exact q11TFromAtan082_exact q11LiteralS005G010082T q11EdgeS005G010082TAtanValue q11EdgeS005G010082T q11EdgeS005G010082TAtanValue_exact
    (by
      have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
      have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
      have hInt3 : 0 < (1 : Int) := by decide +kernel
      have hInt4 : 0 < (1 : Int) := by decide +kernel
      have hInt5 : (0 : Int) * 1 ≤ (2 : Int) * 1 := by decide +kernel
      have hBridge6 : (0 : Rat) ≤ (2 : Rat) := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
      have hBridge7 : q11EdgeS005G010082TAtanValue.lo = N3.frac (931019601371) (1099511627776) := by simp only [q11EdgeS005G010082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge8 : q11EdgeS005G010082TAtanValue.hi = N3.frac (931019601373) (1099511627776) := by simp only [q11EdgeS005G010082TAtanValue, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge9 : q11EdgeS005G010082T.lo = N3.frac (931019601371) (549755813888) := by simp only [q11EdgeS005G010082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hBridge10 : q11EdgeS005G010082T.hi = N3.frac (931019601373) (549755813888) := by simp only [q11EdgeS005G010082T, N3.frac, Int.cast_neg, Int.cast_ofNat, Int.cast_zero, Int.cast_one]
      have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt14 : (2 : Int) * (931019601371 : Int) * (549755813888 : Int) = (931019601371 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge15 : ((2 : Rat) * q11EdgeS005G010082TAtanValue.lo) = N3.frac (931019601371) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge7).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
      have hInt16 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt18 : (931019601371 : Int) * 549755813888 = (931019601371 : Int) * 549755813888 := by decide +kernel
      have hBridge19 : ((2 : Rat) * q11EdgeS005G010082TAtanValue.lo) = q11EdgeS005G010082T.lo := by simpa only [hBridge15, hBridge9] using N3.eq hInt16 hInt17 hInt18
      have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
      have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
      have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt23 : (2 : Int) * (931019601373 : Int) * (549755813888 : Int) = (931019601373 : Int) * 1 * 1099511627776 := by decide +kernel
      have hBridge24 : ((2 : Rat) * q11EdgeS005G010082TAtanValue.hi) = N3.frac (931019601373) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge8).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
      have hInt25 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt26 : (549755813888 : Int) ≠ 0 := by decide +kernel
      have hInt27 : (931019601373 : Int) * 549755813888 = (931019601373 : Int) * 549755813888 := by decide +kernel
      have hBridge28 : ((2 : Rat) * q11EdgeS005G010082TAtanValue.hi) = q11EdgeS005G010082T.hi := by simpa only [hBridge24, hBridge10] using N3.eq hInt25 hInt26 hInt27
      simp only [q11QIFields082, smul, if_pos hBridge6]
      exact ⟨hBridge19, hBridge28⟩)

end Li2Lean.P0.Q11Data
end
